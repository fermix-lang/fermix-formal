"""Unit tests for the executable Lean 4 translation validator CLI (`lake exe fmx-tv`)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def run_fmx_tv(*args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return subprocess.run(
        ["lake", "exe", "fmx-tv", *args],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


def write_witness(directory: Path, filename: str, payload: dict[str, Any]) -> Path:
    path = directory / filename
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return path


def has_lake() -> bool:
    elan_bin = str(Path.home() / ".elan" / "bin")
    path = f"{elan_bin}:{os.environ.get('PATH', '')}"
    return shutil.which("lake", path=path) is not None


@unittest.skipUnless(has_lake(), "requires Lean/lake toolchain (executed in lean_build workflow)")
class FmxTvCliTests(unittest.TestCase):
    def test_self_test_passes_all_positive_and_negative_cases(self) -> None:
        proc = run_fmx_tv("--self-test")
        self.assertEqual(proc.returncode, 0, msg=f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
        self.assertIn("fmx-tv --self-test:", proc.stdout)
        self.assertIn("pos_inline_defer_print", proc.stdout)
        self.assertIn("neg_dropped_defer_print", proc.stdout)
        self.assertIn("neg_swapped_lifo_order", proc.stdout)
        self.assertIn("neg_errdefer_fires_on_retOk", proc.stdout)
        self.assertIn("neg_missing_sink_reinit", proc.stdout)

    def test_check_positive_defer_and_sink_reinit_witnesses_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            pos_defer = {
                "schema": "fmx-tv-v1",
                "name": "defer_inline_print",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 42}},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "builtinPrint", "val": 1},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "builtinPrint", "val": 1},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "builtinPrint", "val": 42},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
            }
            path1 = write_witness(tmp, "pos_defer.json", pos_defer)
            proc1 = run_fmx_tv("--check", str(path1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            verdict1 = json.loads(proc1.stdout)
            self.assertEqual(verdict1["status"], "PASS")
            self.assertEqual(verdict1["schema"], "fmx-tv-v1")
            self.assertEqual(verdict1["name"], "defer_inline_print")
            self.assertEqual(verdict1["result"]["outcome"], {"kind": "retOk", "val": 0})
            self.assertEqual(
                verdict1["result"]["trace"],
                [{"event": "print", "val": 1}, {"event": "print", "val": 42}],
            )

            pos_sink = {
                "schema": "fmx-tv-v1",
                "name": "sink_reinit_with_defer",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 77}},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "sinkReinit", "varId": 0, "val": 10},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "sinkReinit", "varId": 0, "val": 10},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "builtinPrint", "val": 77},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
            }
            path2 = write_witness(tmp, "pos_sink.json", pos_sink)
            proc2 = run_fmx_tv("--check", str(path2))
            self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
            verdict2 = json.loads(proc2.stdout)
            self.assertEqual(verdict2["status"], "PASS")
            self.assertEqual(
                verdict2["result"]["trace"],
                [
                    {"event": "drop", "varId": 0},
                    {"event": "sinkReinit", "varId": 0, "val": 10},
                    {"event": "print", "val": 77},
                ],
            )

    def test_check_negative_witnesses_fail_with_expected_and_actual_diff(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # 1. Dropped @print(42) inside defer
            dropped = {
                "schema": "fmx-tv-v1",
                "name": "dropped_defer_print",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 42}},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "builtinPrint", "val": 1},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "builtinPrint", "val": 1},
                    "s2": {"op": "retOk", "val": 0},
                },
            }
            p_drop = write_witness(tmp, "neg_dropped.json", dropped)
            proc_drop = run_fmx_tv("--check", str(p_drop))
            self.assertEqual(proc_drop.returncode, 1)
            v_drop = json.loads(proc_drop.stdout)
            self.assertEqual(v_drop["status"], "FAIL")
            self.assertEqual(
                v_drop["expected"]["trace"],
                [{"event": "print", "val": 1}, {"event": "print", "val": 42}],
            )
            self.assertEqual(v_drop["actual"]["trace"], [{"event": "print", "val": 1}])

            # 2. Swapped LIFO order
            swapped = {
                "schema": "fmx-tv-v1",
                "name": "swapped_lifo",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 1}},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 2}},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "builtinPrint", "val": 1},
                    "s2": {
                        "op": "seq",
                        "s1": {"op": "builtinPrint", "val": 2},
                        "s2": {"op": "retOk", "val": 0},
                    },
                },
            }
            p_swap = write_witness(tmp, "neg_swapped.json", swapped)
            proc_swap = run_fmx_tv("--check", str(p_swap))
            self.assertEqual(proc_swap.returncode, 1)
            v_swap = json.loads(proc_swap.stdout)
            self.assertEqual(v_swap["status"], "FAIL")
            self.assertEqual(
                v_swap["expected"]["trace"],
                [{"event": "print", "val": 2}, {"event": "print", "val": 1}],
            )
            self.assertEqual(
                v_swap["actual"]["trace"],
                [{"event": "print", "val": 1}, {"event": "print", "val": 2}],
            )

    def test_check_rejects_defer_in_lowered_and_bad_schema(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            residual_defer = {
                "schema": "fmx-tv-v1",
                "name": "residual_defer_in_core",
                "surface": {"op": "skip"},
                "lowered": {"op": "defer", "body": {"op": "skip"}},
            }
            p1 = write_witness(tmp, "bad_core.json", residual_defer)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 2)
            self.assertIn("disallowed surface-only op", proc1.stderr)

            bad_schema = {
                "schema": "fmx-tv-v999",
                "surface": {"op": "skip"},
                "lowered": {"op": "skip"},
            }
            p2 = write_witness(tmp, "bad_schema.json", bad_schema)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 2)
            self.assertIn("unsupported schema", proc2.stderr)


if __name__ == "__main__":
    unittest.main()
