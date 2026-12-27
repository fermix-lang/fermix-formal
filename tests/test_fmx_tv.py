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
        # v1 cases
        self.assertIn("pos_inline_defer_print", proc.stdout)
        self.assertIn("neg_dropped_defer_print", proc.stdout)
        self.assertIn("neg_swapped_lifo_order", proc.stdout)
        self.assertIn("neg_errdefer_fires_on_retOk", proc.stdout)
        self.assertIn("neg_missing_sink_reinit", proc.stdout)
        # v2 drop & bce cases
        self.assertIn("pos_v2_drop_cond_move_taken", proc.stdout)
        self.assertIn("pos_v2_drop_overwrite_live", proc.stdout)
        self.assertIn("neg_v2_drop_double_drop_after_move", proc.stdout)
        self.assertIn("neg_v2_drop_missed_scope_drop", proc.stdout)
        self.assertIn("pos_v2_bce_guarded_loop_in_bounds", proc.stdout)
        self.assertIn("neg_v2_bce_unguarded_oob_loop", proc.stdout)
        self.assertIn("neg_v2_bce_elided_guard_oob_loop", proc.stdout)
        # v2 cursor-bce cases
        self.assertIn("pos_v2_cursor_bce_all_intrinsics", proc.stdout)
        self.assertIn("pos_v2_cursor_bce_non_elided_safe", proc.stdout)
        self.assertIn("neg_v2_cursor_bce_oob_load_u64_le", proc.stdout)
        self.assertIn("neg_v2_cursor_bce_violated_guard", proc.stdout)
        self.assertIn("neg_v2_cursor_bce_width_mismatch", proc.stdout)
        # v3 cfg & core-ir cases
        self.assertIn("pos_v3_cfg_branch_join_and_buf_fill", proc.stdout)
        self.assertIn("neg_v3_cfg_use_after_move", proc.stdout)
        self.assertIn("neg_v3_cfg_uninit_buf_read", proc.stdout)
        self.assertIn("pos_v3_core_ir_all_four_passes", proc.stdout)
        self.assertIn("neg_v3_core_ir_non_exhaustive_match", proc.stdout)
        self.assertIn("neg_v3_core_ir_escaping_closure", proc.stdout)
        self.assertIn("pos_v3_core_ir_anf_seq", proc.stdout)
        self.assertIn("neg_v3_core_ir_invalid_anf_eval_order", proc.stdout)
        self.assertIn("neg_v3_core_ir_zero_anf_bindings", proc.stdout)
        # v3 c23-refinement cases
        self.assertIn("pos_v3_c23_refinement_all_ops", proc.stdout)
        self.assertIn("neg_v3_c23_missing_wrapv", proc.stdout)
        self.assertIn("neg_v3_c23_raw_unaligned_deref", proc.stdout)
        self.assertIn("neg_v3_c23_unguarded_memcpy_fixed", proc.stdout)
        self.assertIn("neg_v3_c23_uninit_stack_read", proc.stdout)
        self.assertIn("neg_v3_c23_escaping_stack_slot", proc.stdout)
        # v3 borrow-slice cases
        self.assertIn("pos_v3_borrow_slice_shared_read_and_flatten_ok", proc.stdout)
        self.assertIn("neg_v3_borrow_slice_mutated_in_param", proc.stdout)
        self.assertIn("neg_v3_borrow_slice_inout_in_alias", proc.stdout)
        self.assertIn("neg_v3_borrow_slice_inout_inout_alias", proc.stdout)
        self.assertIn("neg_v3_borrow_slice_escaping_slice", proc.stdout)
        self.assertIn("neg_v3_borrow_slice_flatten_large_byval", proc.stdout)
        # v3 source cross-check cases
        self.assertIn("pos_v3_crosscheck_dynamic_subslice_clean", proc.stdout)
        self.assertIn("neg_v3_crosscheck_tampered_c_idx_check", proc.stdout)
        self.assertIn("neg_v3_crosscheck_c_define_evasion", proc.stdout)
        self.assertIn("neg_v3_crosscheck_c_indirect_fp_call", proc.stdout)
        self.assertIn("neg_v3_crosscheck_omitted_flatten_fn", proc.stdout)
        self.assertIn("neg_v3_crosscheck_downgraded_inout_to_in", proc.stdout)
        self.assertIn("neg_v3_crosscheck_c_inline_asm_or_goto", proc.stdout)
        self.assertIn("neg_v3_crosscheck_dropped_c_guard_skeleton", proc.stdout)
        self.assertIn("pos_v3_crosscheck_unsigned_sub_early_exit_guarded", proc.stdout)
        self.assertIn("pos_v3_crosscheck_unsigned_sub_branch_and_const_guarded", proc.stdout)
        self.assertIn("neg_v3_crosscheck_unsigned_sub_missing_lower_bound", proc.stdout)
        self.assertIn("neg_v3_crosscheck_unsigned_sub_insufficient_lower_bound", proc.stdout)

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

    def test_check_v2_drop_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: conditional move taken (var 0 moved, zero drops)
            pos_drop_move = {
                "schema": "fmx-tv-v2",
                "kind": "drop",
                "name": "drop_cond_move_taken",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "varDecl", "varId": 0},
                    "s2": {
                        "op": "branch",
                        "cond": True,
                        "t": {"op": "sinkMove", "varId": 0},
                        "e": {"op": "nop"},
                    },
                },
                "lowered": {
                    "op": "seq",
                    "s1": {
                        "op": "seq",
                        "s1": {"op": "flagSet", "varId": 0},
                        "s2": {
                            "op": "branch",
                            "cond": True,
                            "t": {"op": "flagClear", "varId": 0},
                            "e": {"op": "nop"},
                        },
                    },
                    "s2": {"op": "ifFlagDrop", "varId": 0},
                },
            }
            p1 = write_witness(tmp, "pos_v2_drop_move.json", pos_drop_move)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v2")
            self.assertEqual(v1["kind"], "drop")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["result"]["trace"], [])

            # Positive: overwrite live variable drops old + new
            pos_drop_overwrite = {
                "schema": "fmx-tv-v2",
                "kind": "drop",
                "name": "drop_overwrite_live",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "varDecl", "varId": 1},
                    "s2": {"op": "overwrite", "varId": 1},
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "flagSet", "varId": 1},
                    "s2": {
                        "op": "seq",
                        "s1": {
                            "op": "seq",
                            "s1": {"op": "ifFlagDrop", "varId": 1},
                            "s2": {"op": "flagSet", "varId": 1},
                        },
                        "s2": {"op": "ifFlagDrop", "varId": 1},
                    },
                },
            }
            p2 = write_witness(tmp, "pos_v2_drop_overwrite.json", pos_drop_overwrite)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
            v2 = json.loads(proc2.stdout)
            self.assertEqual(v2["status"], "PASS")
            self.assertEqual(
                v2["result"]["trace"],
                [{"event": "drop", "varId": 1}, {"event": "drop", "varId": 1}],
            )

            # Negative: double-drop / drop-after-move (missing flagClear)
            neg_double_drop = {
                "schema": "fmx-tv-v2",
                "kind": "drop",
                "name": "drop_double_drop_bug",
                "surface": pos_drop_move["surface"],
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "flagSet", "varId": 0},
                    "s2": {
                        "op": "seq",
                        "s1": {
                            "op": "branch",
                            "cond": True,
                            "t": {"op": "nop"},
                            "e": {"op": "nop"},
                        },
                        "s2": {"op": "ifFlagDrop", "varId": 0},
                    },
                },
            }
            p3 = write_witness(tmp, "neg_v2_double_drop.json", neg_double_drop)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            v3 = json.loads(proc3.stdout)
            self.assertEqual(v3["schema"], "fmx-tv-v2")
            self.assertEqual(v3["kind"], "drop")
            self.assertEqual(v3["status"], "FAIL")
            self.assertEqual(v3["expected"]["trace"], [])
            self.assertEqual(v3["actual"]["trace"], [{"event": "drop", "varId": 0}])

    def test_check_v2_bce_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: guarded loop in bounds (bound=3 <= len=4)
            pos_bce_loop = {
                "schema": "fmx-tv-v2",
                "kind": "bce",
                "name": "bce_guarded_loop_3_4",
                "surface": {"op": "guardedLoop", "bound": 3, "len": 4},
                "lowered": {"op": "guardedUncheckedLoop", "bound": 3, "len": 4},
            }
            p1 = write_witness(tmp, "pos_v2_bce_loop.json", pos_bce_loop)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v2")
            self.assertEqual(v1["kind"], "bce")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["result"]["outcome"], {"kind": "ok"})
            self.assertEqual(
                v1["result"]["trace"],
                [
                    {"event": "access", "idx": 0},
                    {"event": "access", "idx": 1},
                    {"event": "access", "idx": 2},
                ],
            )

            # Positive: seq with checkedIdx -> uncheckedIdx when in bounds
            pos_bce_idx = {
                "schema": "fmx-tv-v2",
                "kind": "bce",
                "name": "bce_checked_to_unchecked_idx",
                "surface": {
                    "op": "seq",
                    "s1": {"op": "checkedIdx", "idx": 1, "len": 4},
                    "s2": {"op": "nop"},
                },
                "lowered": {
                    "op": "seq",
                    "s1": {"op": "uncheckedIdx", "idx": 1},
                    "s2": {"op": "nop"},
                },
            }
            p2 = write_witness(tmp, "pos_v2_bce_idx.json", pos_bce_idx)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
            v2 = json.loads(proc2.stdout)
            self.assertEqual(v2["status"], "PASS")
            self.assertEqual(v2["result"]["trace"], [{"event": "access", "idx": 1}])

            # Negative: unguarded OOB BCE (bound=4, len=3)
            neg_bce_oob = {
                "schema": "fmx-tv-v2",
                "kind": "bce",
                "name": "bce_unguarded_oob_4_3",
                "surface": {"op": "checkedLoop", "bound": 4, "len": 3},
                "lowered": {"op": "uncheckedLoop", "bound": 4},
            }
            p3 = write_witness(tmp, "neg_v2_bce_oob.json", neg_bce_oob)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            v3 = json.loads(proc3.stdout)
            self.assertEqual(v3["schema"], "fmx-tv-v2")
            self.assertEqual(v3["kind"], "bce")
            self.assertEqual(v3["status"], "FAIL")
            self.assertEqual(v3["expected"]["outcome"], {"kind": "oobTrap", "idx": 3, "len": 3})
            self.assertEqual(v3["actual"]["outcome"], {"kind": "ok"})
            self.assertEqual(len(v3["expected"]["trace"]), 3)
            self.assertEqual(len(v3["actual"]["trace"]), 4)

            # Negative: elided guard on guardedLoop(4, 3) -> uncheckedLoop(4)
            neg_bce_elided = {
                "schema": "fmx-tv-v2",
                "kind": "bce",
                "name": "bce_elided_guard_4_3",
                "surface": {"op": "guardedLoop", "bound": 4, "len": 3},
                "lowered": {"op": "uncheckedLoop", "bound": 4},
            }
            p4 = write_witness(tmp, "neg_v2_bce_elided.json", neg_bce_elided)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            v4 = json.loads(proc4.stdout)
            self.assertEqual(v4["status"], "FAIL")
            self.assertEqual(v4["expected"]["trace"], [])
            self.assertEqual(len(v4["actual"]["trace"]), 4)

    def test_check_v2_cursor_bce_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: all 6 cursor-bce intrinsics elided safely within guard
            pos_cursor = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_all_intrinsics",
                "guard": {"pos": 0, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "idx", "offset": 0, "width": 1, "elided": True},
                    {"op": "load_u16_le", "offset": 2, "width": 2, "elided": True},
                    {"op": "load_u32_le", "offset": 4, "width": 4, "elided": True},
                    {"op": "load_u64_le", "offset": 8, "width": 8, "elided": True},
                    {"op": "copy_8", "offset": 0, "width": 8, "elided": True},
                    {"op": "copy_16", "offset": 0, "width": 16, "elided": True},
                ],
            }
            p1 = write_witness(tmp, "pos_v2_cursor_bce.json", pos_cursor)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v2")
            self.assertEqual(v1["kind"], "cursor-bce")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["accessCount"], 6)

            # Positive: non-elided access retains runtime bounds check even when guard violated
            pos_non_elided = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_non_elided_safe",
                "guard": {"pos": 60, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "load_u64_le", "offset": 20, "width": 8, "elided": False},
                ],
            }
            p2 = write_witness(tmp, "pos_v2_cursor_non_elided.json", pos_non_elided)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
            v2 = json.loads(proc2.stdout)
            self.assertEqual(v2["status"], "PASS")

            # Negative: elided OOB load_u64_le (offset 10 + width 8 > margin 16)
            neg_oob = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_oob_u64",
                "guard": {"pos": 0, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "load_u64_le", "offset": 10, "width": 8, "elided": True},
                ],
            }
            p3 = write_witness(tmp, "neg_v2_cursor_oob.json", neg_oob)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            v3 = json.loads(proc3.stdout)
            self.assertEqual(v3["schema"], "fmx-tv-v2")
            self.assertEqual(v3["kind"], "cursor-bce")
            self.assertEqual(v3["status"], "FAIL")
            self.assertEqual(v3["failure"]["reason"], "offsetOutOfMargin")

            # Negative: violated guard (pos 56 + margin 16 > len 64)
            neg_guard = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_violated_guard",
                "guard": {"pos": 56, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "load_u64_le", "offset": 0, "width": 8, "elided": True},
                ],
            }
            p4 = write_witness(tmp, "neg_v2_cursor_guard.json", neg_guard)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            v4 = json.loads(proc4.stdout)
            self.assertEqual(v4["status"], "FAIL")
            self.assertEqual(v4["failure"]["reason"], "guardViolated")

            # Negative: width mismatch (load_u64_le with width 4)
            neg_width = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_width_mismatch",
                "guard": {"pos": 0, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "load_u64_le", "offset": 0, "width": 4, "elided": True},
                ],
            }
            p5 = write_witness(tmp, "neg_v2_cursor_width.json", neg_width)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 1)
            v5 = json.loads(proc5.stdout)
            self.assertEqual(v5["status"], "FAIL")
            self.assertEqual(v5["failure"]["reason"], "widthMismatch")

            # Decode error: unknown cursor-bce op -> exit code 2
            bad_op = {
                "schema": "fmx-tv-v2",
                "kind": "cursor-bce",
                "name": "cursor_bce_bad_op",
                "guard": {"pos": 0, "margin": 16, "len": 64},
                "accesses": [
                    {"op": "load_u128_le", "offset": 0, "width": 16, "elided": True},
                ],
            }
            p6 = write_witness(tmp, "bad_v2_cursor_op.json", bad_op)
            proc6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(proc6.returncode, 2)
            self.assertIn("unknown cursor-bce op", proc6.stderr)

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

            bad_v2_kind = {
                "schema": "fmx-tv-v2",
                "kind": "unknown",
                "surface": {"op": "nop"},
                "lowered": {"op": "nop"},
            }
            p3 = write_witness(tmp, "bad_kind.json", bad_v2_kind)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 2)
            self.assertIn("unsupported fmx-tv-v2 kind", proc3.stderr)

            bad_v2_drop_core = {
                "schema": "fmx-tv-v2",
                "kind": "drop",
                "surface": {"op": "nop"},
                "lowered": {"op": "varDecl", "varId": 0},
            }
            p4 = write_witness(tmp, "bad_drop_core.json", bad_v2_drop_core)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 2)
            self.assertIn("disallowed surface-only op", proc4.stderr)

            bad_v2_bce_surf = {
                "schema": "fmx-tv-v2",
                "kind": "bce",
                "surface": {"op": "uncheckedLoop", "bound": 2},
                "lowered": {"op": "nop"},
            }
            p5 = write_witness(tmp, "bad_bce_surf.json", bad_v2_bce_surf)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 2)
            self.assertIn("disallowed core-only op", proc5.stderr)



    def test_check_v3_cfg_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: diamond branch join + buf_fill + dead-edge pruning after return
            pos_cfg = {
                "schema": "fmx-tv-v3",
                "kind": "cfg",
                "source": "examples/cfg_ok.fmx",
                "functions": [
                    {
                        "name": "cfg_diamond",
                        "entry": 0,
                        "symbols": [
                            {"id": 0, "name": "x", "isDrop": True, "isUninitBuf": False, "bufLen": 0},
                            {"id": 1, "name": "buf", "isDrop": False, "isUninitBuf": True, "bufLen": 16},
                        ],
                        "blocks": [
                            {
                                "id": 0, "reachable": True, "terminator": "branch", "succs": [1, 2],
                                "moveIn": [0, 0], "moveOut": [1, 1],
                                "initIn": [0, 0], "initOut": [3, 1],
                                "ops": [{"op": "decl", "sym": 0}, {"op": "decl", "sym": 1}],
                            },
                            {
                                "id": 1, "reachable": True, "terminator": "jump", "succs": [3],
                                "moveIn": [1, 1], "moveOut": [2, 1],
                                "initIn": [3, 1], "initOut": [3, 3],
                                "ops": [{"op": "move", "sym": 0}, {"op": "buf_fill", "sym": 1}, {"op": "buf_read", "sym": 1}],
                            },
                            {
                                "id": 2, "reachable": True, "terminator": "jump", "succs": [3],
                                "moveIn": [1, 1], "moveOut": [1, 1],
                                "initIn": [3, 1], "initOut": [3, 3],
                                "ops": [{"op": "use", "sym": 0}, {"op": "buf_fill", "sym": 1}],
                            },
                            {
                                "id": 3, "reachable": True, "terminator": "return", "succs": [99],
                                "moveIn": [3, 1], "moveOut": [1, 1],
                                "initIn": [3, 3], "initOut": [3, 3],
                                "ops": [{"op": "assign", "sym": 0}, {"op": "use", "sym": 0}, {"op": "buf_read", "sym": 1}],
                            },
                        ],
                    }
                ],
            }
            p1 = write_witness(tmp, "pos_v3_cfg.json", pos_cfg)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v3")
            self.assertEqual(v1["kind"], "cfg")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["functionCount"], 1)

            # Negative 1: use-after-move (E1002)
            neg_uam = {
                "schema": "fmx-tv-v3",
                "kind": "cfg",
                "source": "examples/cfg_uam.fmx",
                "functions": [
                    {
                        "name": "uam",
                        "entry": 0,
                        "symbols": [{"id": 0, "name": "x", "isDrop": True, "isUninitBuf": False, "bufLen": 0}],
                        "blocks": [
                            {
                                "id": 0, "reachable": True, "terminator": "return", "succs": [],
                                "moveIn": [0], "moveOut": [2],
                                "initIn": [0], "initOut": [3],
                                "ops": [{"op": "decl", "sym": 0}, {"op": "move", "sym": 0}, {"op": "use", "sym": 0}],
                            }
                        ],
                    }
                ],
            }
            p2 = write_witness(tmp, "neg_v3_cfg_uam.json", neg_uam)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 1)
            v2 = json.loads(proc2.stdout)
            self.assertEqual(v2["status"], "FAIL")
            self.assertEqual(v2["failure"]["reason"], "useAfterMove")

            # Negative 2: uninit buffer read (E3001/E3002)
            neg_ubuf = {
                "schema": "fmx-tv-v3",
                "kind": "cfg",
                "source": "examples/cfg_ubuf.fmx",
                "functions": [
                    {
                        "name": "ubuf",
                        "entry": 0,
                        "symbols": [{"id": 0, "name": "b", "isDrop": False, "isUninitBuf": True, "bufLen": 32}],
                        "blocks": [
                            {
                                "id": 0, "reachable": True, "terminator": "return", "succs": [],
                                "moveIn": [0], "moveOut": [1],
                                "initIn": [0], "initOut": [1],
                                "ops": [{"op": "decl", "sym": 0}, {"op": "buf_read", "sym": 0}],
                            }
                        ],
                    }
                ],
            }
            p3 = write_witness(tmp, "neg_v3_cfg_ubuf.json", neg_ubuf)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            v3 = json.loads(proc3.stdout)
            self.assertEqual(v3["status"], "FAIL")
            self.assertEqual(v3["failure"]["reason"], "uninitBufRead")

            # Negative 3: unsound edge join (moveOut=[2] not <= moveIn=[1])
            neg_edge = {
                "schema": "fmx-tv-v3",
                "kind": "cfg",
                "source": "examples/cfg_edge.fmx",
                "functions": [
                    {
                        "name": "bad_edge",
                        "entry": 0,
                        "symbols": [{"id": 0, "name": "x", "isDrop": True, "isUninitBuf": False, "bufLen": 0}],
                        "blocks": [
                            {
                                "id": 0, "reachable": True, "terminator": "jump", "succs": [1],
                                "moveIn": [0], "moveOut": [2],
                                "initIn": [0], "initOut": [3],
                                "ops": [{"op": "decl", "sym": 0}, {"op": "move", "sym": 0}],
                            },
                            {
                                "id": 1, "reachable": True, "terminator": "return", "succs": [],
                                "moveIn": [1], "moveOut": [1],
                                "initIn": [3], "initOut": [3],
                                "ops": [{"op": "use", "sym": 0}],
                            },
                        ],
                    }
                ],
            }
            p4 = write_witness(tmp, "neg_v3_cfg_edge.json", neg_edge)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            v4 = json.loads(proc4.stdout)
            self.assertEqual(v4["status"], "FAIL")
            self.assertEqual(v4["failure"]["reason"], "edgeMoveNotLe")

            # Decode error: invalid lattice code 9 -> exit code 2
            bad_lat = {
                "schema": "fmx-tv-v3",
                "kind": "cfg",
                "source": "examples/cfg_bad_lat.fmx",
                "functions": [
                    {
                        "name": "bad_lat",
                        "entry": 0,
                        "symbols": [{"id": 0, "name": "x", "isDrop": True, "isUninitBuf": False, "bufLen": 0}],
                        "blocks": [
                            {
                                "id": 0, "reachable": True, "terminator": "return", "succs": [],
                                "moveIn": [9], "moveOut": [1],
                                "initIn": [0], "initOut": [3],
                                "ops": [],
                            }
                        ],
                    }
                ],
            }
            p5 = write_witness(tmp, "bad_v3_cfg_lat.json", bad_lat)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 2)
            self.assertIn("invalid MoveLat code", proc5.stderr)

    def test_check_v3_core_ir_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: all 4 lowering passes valid
            pos_core = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/core_ok.fmx",
                "functions": [
                    {
                        "name": "main",
                        "isGenericInstance": False,
                        "mangledName": "main",
                        "loweringSteps": [
                            {
                                "pass": "match_enum",
                                "enumName": "Opt",
                                "variantCount": 2,
                                "coveredVariants": 2,
                                "hasWildcard": False,
                                "exhaustive": True,
                            },
                            {
                                "pass": "try_catch",
                                "fallibleCalls": 1,
                                "catchHandlers": 1,
                                "errPropagations": 1,
                                "errDefersRunBeforeReturn": True,
                            },
                            {
                                "pass": "closure_env",
                                "closureName": "__closure_0",
                                "capturedSyms": ["x"],
                                "escaping": False,
                                "envStructFields": 1,
                            },
                            {
                                "pass": "monomorph",
                                "templateName": "id",
                                "typeArgs": ["i64"],
                                "instanceName": "id__i64",
                                "topoOrderIndex": 0,
                            },
                            {
                                "pass": "monomorph",
                                "templateName": "id",
                                "typeArgs": ["u64"],
                                "instanceName": "id__u64",
                                "topoOrderIndex": 1,
                            },
                            {
                                "pass": "anf_seq",
                                "evalOrder": "left-to-right",
                                "bindingCount": 3,
                            },
                        ],
                        "surfaceOpCount": 5,
                        "coreOpCount": 5,
                    }
                ],
            }
            p1 = write_witness(tmp, "pos_v3_core_ir.json", pos_core)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v3")
            self.assertEqual(v1["kind"], "core-ir")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["functionCount"], 1)

            # Negative 1: non-exhaustive match_enum
            neg_match = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_match.fmx",
                "functions": [
                    {
                        "name": "f", "isGenericInstance": False, "mangledName": "f",
                        "loweringSteps": [
                            {
                                "pass": "match_enum", "enumName": "Color",
                                "variantCount": 3, "coveredVariants": 2,
                                "hasWildcard": False, "exhaustive": True,
                            }
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p2 = write_witness(tmp, "neg_v3_core_match.json", neg_match)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 1)
            self.assertEqual(json.loads(proc2.stdout)["failure"]["reason"], "invalidMatchEnum")

            # Negative 2: try_catch missing errdefer
            neg_try = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_try.fmx",
                "functions": [
                    {
                        "name": "g", "isGenericInstance": False, "mangledName": "g",
                        "loweringSteps": [
                            {
                                "pass": "try_catch", "fallibleCalls": 1,
                                "catchHandlers": 1, "errPropagations": 0,
                                "errDefersRunBeforeReturn": False,
                            }
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p3 = write_witness(tmp, "neg_v3_core_try.json", neg_try)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            self.assertEqual(json.loads(proc3.stdout)["failure"]["reason"], "invalidTryCatch")

            # Negative 3: conflicting monomorph instance
            neg_mono = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_mono.fmx",
                "functions": [
                    {
                        "name": "m", "isGenericInstance": True, "mangledName": "id__i64",
                        "loweringSteps": [
                            {
                                "pass": "monomorph", "templateName": "id",
                                "typeArgs": ["i64"], "instanceName": "id__i64", "topoOrderIndex": 0,
                            },
                            {
                                "pass": "monomorph", "templateName": "id",
                                "typeArgs": ["u64"], "instanceName": "id__i64", "topoOrderIndex": 1,
                            },
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p4 = write_witness(tmp, "neg_v3_core_mono.json", neg_mono)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            self.assertEqual(json.loads(proc4.stdout)["failure"]["reason"], "conflictingMonomorphInstance")

            # Negative 4: non-monotone topoOrderIndex
            neg_topo = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_topo.fmx",
                "functions": [
                    {
                        "name": "m2", "isGenericInstance": True, "mangledName": "id__i64",
                        "loweringSteps": [
                            {
                                "pass": "monomorph", "templateName": "id",
                                "typeArgs": ["i64"], "instanceName": "id__i64", "topoOrderIndex": 2,
                            },
                            {
                                "pass": "monomorph", "templateName": "id",
                                "typeArgs": ["u64"], "instanceName": "id__u64", "topoOrderIndex": 1,
                            },
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p5 = write_witness(tmp, "neg_v3_core_topo.json", neg_topo)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 1)
            self.assertEqual(json.loads(proc5.stdout)["failure"]["reason"], "nonMonotoneTopoOrder")

            # Negative 5: anf_seq invalid evalOrder
            neg_anf_order = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_anf_order.fmx",
                "functions": [
                    {
                        "name": "a1", "isGenericInstance": False, "mangledName": "a1",
                        "loweringSteps": [
                            {
                                "pass": "anf_seq",
                                "evalOrder": "right-to-left",
                                "bindingCount": 2,
                            },
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p5b = write_witness(tmp, "neg_v3_core_anf_order.json", neg_anf_order)
            proc5b = run_fmx_tv("--check", str(p5b))
            self.assertEqual(proc5b.returncode, 1)
            self.assertEqual(json.loads(proc5b.stdout)["failure"]["reason"], "invalidAnfSeq")

            # Negative 6: anf_seq zero bindingCount
            neg_anf_zero = {
                "schema": "fmx-tv-v3",
                "kind": "core-ir",
                "source": "examples/bad_anf_zero.fmx",
                "functions": [
                    {
                        "name": "a2", "isGenericInstance": False, "mangledName": "a2",
                        "loweringSteps": [
                            {
                                "pass": "anf_seq",
                                "evalOrder": "left-to-right",
                                "bindingCount": 0,
                            },
                        ],
                        "surfaceOpCount": 2, "coreOpCount": 2,
                    }
                ],
            }
            p5c = write_witness(tmp, "neg_v3_core_anf_zero.json", neg_anf_zero)
            proc5c = run_fmx_tv("--check", str(p5c))
            self.assertEqual(proc5c.returncode, 1)
            self.assertEqual(json.loads(proc5c.stdout)["failure"]["reason"], "invalidAnfSeq")

            # Decode error: unknown v3 kind -> exit code 2
            bad_v3_kind = {
                "schema": "fmx-tv-v3",
                "kind": "bogus",
                "source": "examples/bad.fmx",
                "functions": [],
            }
            p6 = write_witness(tmp, "bad_v3_kind.json", bad_v3_kind)
            proc6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(proc6.returncode, 2)
            self.assertIn("unsupported fmx-tv-v3 kind", proc6.stderr)

    def test_check_v3_c23_refinement_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: all 4 C23 op kinds + valid stackFrame + -std=c23 -fwrapv
            pos_c23 = {
                "schema": "fmx-tv-v3",
                "kind": "c23-refinement",
                "source": "examples/c23_ok.fmx",
                "compilerFlags": ["-std=c23", "-fwrapv"],
                "functions": [
                    {
                        "name": "add_and_copy",
                        "wrapvEnabled": True,
                        "stackFrames": [
                            {
                                "slot": "x",
                                "sizeBytes": 8,
                                "alignBytes": 8,
                                "initBeforeRead": True,
                                "escapesFrame": False,
                            }
                        ],
                        "ops": [
                            {
                                "kind": "arith_wrapv",
                                "coreOp": "add_i64",
                                "c23Expr": "(a + b)",
                                "signedWrapDefined": True,
                            },
                            {
                                "kind": "memcpy_fixed",
                                "widthBytes": 8,
                                "alignedRequired": False,
                                "boundsGuarded": True,
                                "nonOverlapping": True,
                            },
                            {
                                "kind": "bounds_access",
                                "checkedOrElided": True,
                                "oobTraps": True,
                            },
                            {
                                "kind": "stack_read",
                                "slot": "x",
                                "initialized": True,
                            },
                        ],
                        "rawUnalignedDerefCount": 0,
                        "signedOverflowUbCount": 0,
                        "uninitReadCount": 0,
                        "danglingEscapeCount": 0,
                    }
                ],
            }
            p1 = write_witness(tmp, "pos_v3_c23.json", pos_c23)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v3")
            self.assertEqual(v1["kind"], "c23-refinement")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["functionCount"], 1)

            # Negative 1: missing -fwrapv
            neg_wrapv = json.loads(json.dumps(pos_c23))
            neg_wrapv["compilerFlags"] = ["-std=c23"]
            p2 = write_witness(tmp, "neg_v3_c23_wrapv.json", neg_wrapv)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 1)
            self.assertEqual(json.loads(proc2.stdout)["failure"]["reason"], "missingWrapvFlag")

            # Negative 2: raw unaligned deref count > 0
            neg_raw = json.loads(json.dumps(pos_c23))
            neg_raw["functions"][0]["rawUnalignedDerefCount"] = 1
            p3 = write_witness(tmp, "neg_v3_c23_raw.json", neg_raw)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            self.assertEqual(json.loads(proc3.stdout)["failure"]["reason"], "rawUnalignedDerefDetected")

            # Negative 2b: signed overflow UB count > 0
            neg_signed = json.loads(json.dumps(pos_c23))
            neg_signed["functions"][0]["signedOverflowUbCount"] = 2
            p3b = write_witness(tmp, "neg_v3_c23_signed.json", neg_signed)
            proc3b = run_fmx_tv("--check", str(p3b))
            self.assertEqual(proc3b.returncode, 1)
            v3b = json.loads(proc3b.stdout)
            self.assertEqual(v3b["failure"]["reason"], "signedOverflowUbDetected")
            self.assertEqual(v3b["failure"]["count"], 2)

            # Negative 3: unguarded memcpy_fixed
            neg_memcpy = json.loads(json.dumps(pos_c23))
            neg_memcpy["functions"][0]["ops"][1]["boundsGuarded"] = False
            p4 = write_witness(tmp, "neg_v3_c23_memcpy.json", neg_memcpy)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            self.assertEqual(json.loads(proc4.stdout)["failure"]["reason"], "invalidMemcpyFixed")

            # Negative 4: uninitialized stack_read
            neg_uninit = json.loads(json.dumps(pos_c23))
            neg_uninit["functions"][0]["ops"][3]["initialized"] = False
            p5 = write_witness(tmp, "neg_v3_c23_uninit.json", neg_uninit)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 1)
            self.assertEqual(json.loads(proc5.stdout)["failure"]["reason"], "invalidStackRead")

            # Negative 5: escaping stack slot
            neg_esc = json.loads(json.dumps(pos_c23))
            neg_esc["functions"][0]["stackFrames"][0]["escapesFrame"] = True
            p6 = write_witness(tmp, "neg_v3_c23_escape.json", neg_esc)
            proc6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(proc6.returncode, 1)
            self.assertEqual(json.loads(proc6.stdout)["failure"]["reason"], "invalidStackFrame")

            # Decode error: unknown c23-refinement op kind -> exit code 2
            bad_op = json.loads(json.dumps(pos_c23))
            bad_op["functions"][0]["ops"] = [{"kind": "raw_asm"}]
            p7 = write_witness(tmp, "bad_v3_c23_op.json", bad_op)
            proc7 = run_fmx_tv("--check", str(p7))
            self.assertEqual(proc7.returncode, 2)
            self.assertIn("unknown fmx-tv-v3 c23-refinement op kind", proc7.stderr)


    def test_check_v3_flatten_audit_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # Positive: clean @flatten function + non-annotated helper function
            pos_flatten = {
                "schema": "fmx-tv-v3",
                "kind": "flatten-audit",
                "source": "examples/flatten_ok.fmx",
                "functions": [
                    {
                        "name": "dot_product",
                        "flattenAnnotated": True,
                        "escapeMax": "NoEscape",
                        "aliasingDisjoint": True,
                        "indirectCallCount": 0,
                        "topIntervalCount": 0,
                        "residualAssertCount": 0,
                        "effectMask": 0,
                        "symbols": [
                            {"name": "x", "escape": "NoEscape"},
                            {"name": "acc", "escape": "NoEscape"},
                        ],
                    },
                    {
                        "name": "debug_log",
                        "flattenAnnotated": False,
                        "escapeMax": "GlobalEscape",
                        "aliasingDisjoint": False,
                        "indirectCallCount": 2,
                        "topIntervalCount": 1,
                        "residualAssertCount": 1,
                        "effectMask": 7,
                        "symbols": [
                            {"name": "msg", "escape": "GlobalEscape"},
                        ],
                    },
                ],
            }
            p1 = write_witness(tmp, "pos_v3_flatten.json", pos_flatten)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v3")
            self.assertEqual(v1["kind"], "flatten-audit")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["functionCount"], 2)

            # Negative 1: escapeMax = ArgEscape (SROA blocker)
            neg_esc = json.loads(json.dumps(pos_flatten))
            neg_esc["functions"][0]["escapeMax"] = "ArgEscape"
            p2 = write_witness(tmp, "neg_v3_flatten_esc.json", neg_esc)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 1)
            self.assertEqual(json.loads(proc2.stdout)["failure"]["reason"], "escapeBlocker")

            # Negative 2: symbol escape = GlobalEscape (SROA blocker)
            neg_sym_esc = json.loads(json.dumps(pos_flatten))
            neg_sym_esc["functions"][0]["symbols"][0]["escape"] = "GlobalEscape"
            p3 = write_witness(tmp, "neg_v3_flatten_sym_esc.json", neg_sym_esc)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            self.assertEqual(json.loads(proc3.stdout)["failure"]["reason"], "symbolEscapeBlocker")

            # Negative 3: aliasingDisjoint = False (Vectorization/LICM blocker)
            neg_alias = json.loads(json.dumps(pos_flatten))
            neg_alias["functions"][0]["aliasingDisjoint"] = False
            p4 = write_witness(tmp, "neg_v3_flatten_alias.json", neg_alias)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            self.assertEqual(json.loads(proc4.stdout)["failure"]["reason"], "aliasingBlocker")

            # Negative 4: indirectCallCount > 0 (Inlining/IPA blocker)
            neg_ind = json.loads(json.dumps(pos_flatten))
            neg_ind["functions"][0]["indirectCallCount"] = 1
            p5 = write_witness(tmp, "neg_v3_flatten_indirect.json", neg_ind)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 1)
            self.assertEqual(json.loads(proc5.stdout)["failure"]["reason"], "indirectCallBlocker")

            # Negative 5: topIntervalCount > 0 (SCEV blocker)
            neg_top = json.loads(json.dumps(pos_flatten))
            neg_top["functions"][0]["topIntervalCount"] = 1
            p6 = write_witness(tmp, "neg_v3_flatten_top.json", neg_top)
            proc6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(proc6.returncode, 1)
            self.assertEqual(json.loads(proc6.stdout)["failure"]["reason"], "topIntervalBlocker")

            # Negative 6: effectMask != 0 (effect barrier blocker)
            neg_eff = json.loads(json.dumps(pos_flatten))
            neg_eff["functions"][0]["effectMask"] = 4
            p7 = write_witness(tmp, "neg_v3_flatten_eff.json", neg_eff)
            proc7 = run_fmx_tv("--check", str(p7))
            self.assertEqual(proc7.returncode, 1)
            self.assertEqual(json.loads(proc7.stdout)["failure"]["reason"], "effectBarrierBlocker")

            # Negative 7: residualAssertCount > 0 (residual assert blocker)
            neg_assert = json.loads(json.dumps(pos_flatten))
            neg_assert["functions"][0]["residualAssertCount"] = 2
            p8 = write_witness(tmp, "neg_v3_flatten_assert.json", neg_assert)
            proc8 = run_fmx_tv("--check", str(p8))
            self.assertEqual(proc8.returncode, 1)
            self.assertEqual(json.loads(proc8.stdout)["failure"]["reason"], "residualAssertBlocker")

            # Negative 8: no flattenAnnotated == True function
            neg_no_ann = json.loads(json.dumps(pos_flatten))
            neg_no_ann["functions"][0]["flattenAnnotated"] = False
            p9 = write_witness(tmp, "neg_v3_flatten_no_ann.json", neg_no_ann)
            proc9 = run_fmx_tv("--check", str(p9))
            self.assertEqual(proc9.returncode, 1)
            self.assertEqual(json.loads(proc9.stdout)["failure"]["reason"], "noFlattenAnnotatedFunction")

            # Decode error: invalid escape string -> exit code 2
            bad_esc = json.loads(json.dumps(pos_flatten))
            bad_esc["functions"][0]["escapeMax"] = "HeapEscape"
            p10 = write_witness(tmp, "bad_v3_flatten_esc.json", bad_esc)
            proc10 = run_fmx_tv("--check", str(p10))
            self.assertEqual(proc10.returncode, 2)
            self.assertIn("invalid flatten-audit escape state", proc10.stderr)


    def test_check_v3_borrow_slice_positive_and_negative_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            pos_bs = {
                "schema": "fmx-tv-v3",
                "kind": "borrow-slice",
                "source": "examples/borrow_slice_ok.fmx",
                "functions": [
                    {
                        "name": "hot_dot",
                        "flattenAnnotated": True,
                        "params": [
                            {"name": "a", "mode": "in", "sizeBytes": 256, "mutated": False},
                            {"name": "b", "mode": "in", "sizeBytes": 256, "mutated": False},
                            {"name": "n", "mode": "byVal", "sizeBytes": 8, "mutated": False},
                        ],
                        "callSites": [
                            {
                                "callee": "sum_pair",
                                "args": [
                                    {"root": 0, "mode": "in"},
                                    {"root": 0, "mode": "in"},
                                ],
                            },
                            {
                                "callee": "scan_view",
                                "args": [
                                    {"root": 0, "mode": "in"},
                                    {"root": 0, "mode": "readSlice"},
                                ],
                            },
                        ],
                        "slices": [
                            {"name": "win", "root": 0, "kind": "readSlice", "escapesScope": False},
                        ],
                    },
                    {
                        "name": "cold_helper",
                        "flattenAnnotated": False,
                        "params": [
                            {"name": "big", "mode": "byVal", "sizeBytes": 128, "mutated": False},
                        ],
                        "callSites": [],
                        "slices": [],
                    },
                ],
            }
            p1 = write_witness(tmp, "pos_v3_borrow_slice.json", pos_bs)
            proc1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(proc1.returncode, 0, msg=proc1.stderr)
            v1 = json.loads(proc1.stdout)
            self.assertEqual(v1["schema"], "fmx-tv-v3")
            self.assertEqual(v1["kind"], "borrow-slice")
            self.assertEqual(v1["status"], "PASS")
            self.assertEqual(v1["functionCount"], 2)

            # Negative 1: mutated `in` parameter
            neg_mut = json.loads(json.dumps(pos_bs))
            neg_mut["functions"][0]["params"][0]["mutated"] = True
            p2 = write_witness(tmp, "neg_v3_bs_mut_in.json", neg_mut)
            proc2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(proc2.returncode, 1)
            self.assertEqual(json.loads(proc2.stdout)["failure"]["reason"], "mutatedInParam")

            # Negative 2: inout x in aliasing on same root
            neg_rw = json.loads(json.dumps(pos_bs))
            neg_rw["functions"][0]["callSites"][0]["args"][0]["mode"] = "inout"
            p3 = write_witness(tmp, "neg_v3_bs_rw.json", neg_rw)
            proc3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(proc3.returncode, 1)
            self.assertEqual(json.loads(proc3.stdout)["failure"]["reason"], "aliasingConflict")

            # Negative 3: inout x inout aliasing on same root
            neg_ww = json.loads(json.dumps(pos_bs))
            neg_ww["functions"][0]["callSites"][0]["args"][0]["mode"] = "inout"
            neg_ww["functions"][0]["callSites"][0]["args"][1]["mode"] = "inout"
            p4 = write_witness(tmp, "neg_v3_bs_ww.json", neg_ww)
            proc4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(proc4.returncode, 1)
            self.assertEqual(json.loads(proc4.stdout)["failure"]["reason"], "aliasingConflict")

            # Negative 4: escaping Slice view
            neg_esc = json.loads(json.dumps(pos_bs))
            neg_esc["functions"][0]["slices"][0]["escapesScope"] = True
            p5 = write_witness(tmp, "neg_v3_bs_esc.json", neg_esc)
            proc5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(proc5.returncode, 1)
            self.assertEqual(json.loads(proc5.stdout)["failure"]["reason"], "escapingSliceView")

            # Negative 5: @flatten function with byVal parameter > 64 bytes
            neg_big = json.loads(json.dumps(pos_bs))
            neg_big["functions"][0]["params"][2]["sizeBytes"] = 128
            p6 = write_witness(tmp, "neg_v3_bs_flatten_big.json", neg_big)
            proc6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(proc6.returncode, 1)
            self.assertEqual(json.loads(proc6.stdout)["failure"]["reason"], "flattenLargeByVal")

            # Decode error: invalid param mode -> exit code 2
            bad_mode = json.loads(json.dumps(pos_bs))
            bad_mode["functions"][0]["params"][0]["mode"] = "moveRef"
            p7 = write_witness(tmp, "bad_v3_bs_mode.json", bad_mode)
            proc7 = run_fmx_tv("--check", str(p7))
            self.assertEqual(proc7.returncode, 2)
            self.assertIn("invalid borrow-slice param mode", proc7.stderr)


    def test_check_v3_source_cross_check_cli(self) -> None:
        help_proc = run_fmx_tv("--help")
        self.assertEqual(help_proc.returncode, 0, msg=help_proc.stderr)
        self.assertIn("--source", help_proc.stdout)
        self.assertIn("--c-out", help_proc.stdout)

        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            clean_fmx = (
                "// fmx_idx_check in comment must be ignored\n"
                "@flatten\n"
                "fn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n"
                "    let note = \"fermix_trap in string\";\n"
                "    if 17 <= ct_end && ct_end <= wire.len {\n"
                "        let ct = wire[17..ct_end];\n"
                "        return ct.len;\n"
                "    }\n"
                "    return 0;\n"
                "}\n"
                "@flatten\n"
                "fn parse_dns_tail(in pkt: Slice<u8>, q_next: usize) -> i64 {\n"
                "    if q_next <= pkt.len {\n"
                "        let tail = pkt[q_next..pkt.len];\n"
                "        return tail.len;\n"
                "    }\n"
                "    return -1;\n"
                "}\n"
            )
            clean_c = (
                "/* fmx_idx_check abort (*fp)() inside C comment */\n"
                "#include <stdint.h>\n"
                "#include <string.h>\n"
                "int64_t parse_wire(const uint8_t * restrict wire, uint8_t * restrict out, size_t ct_end, size_t wire_len) {\n"
                "    const char *tag = \"fmx_idx_check fermix_trap\";\n"
                "    if (17 <= ct_end && ct_end <= wire_len) {\n"
                "        size_t n = ct_end - 17;\n"
                "        memcpy(out, wire + 17, n);\n"
                "        return (int64_t)n;\n"
                "    }\n"
                "    return 0;\n"
                "}\n"
                "int64_t parse_dns_tail(const uint8_t * restrict pkt, size_t q_next, size_t pkt_len) {\n"
                "    if (q_next <= pkt_len) {\n"
                "        return (int64_t)(pkt_len - q_next);\n"
                "    }\n"
                "    return -1;\n"
                "}\n"
            )
            clean_witness = {
                "schema": "fmx-tv-v3",
                "kind": "source-cross-check",
                "source": "subslice_ok.fmx",
                "functions": [
                    {
                        "name": "parse_wire",
                        "flattenAnnotated": True,
                        "paramModes": ["in", "inout", "byVal"],
                        "guardCount": 1,
                        "deferCount": 0,
                        "returnCount": 2,
                    },
                    {
                        "name": "parse_dns_tail",
                        "flattenAnnotated": True,
                        "paramModes": ["in", "byVal"],
                        "guardCount": 1,
                        "deferCount": 0,
                        "returnCount": 2,
                    },
                ],
            }

            fmx_p = tmp / "ok.fmx"
            c_p = tmp / "ok.c"
            fmx_p.write_text(clean_fmx, encoding="utf-8")
            c_p.write_text(clean_c, encoding="utf-8")
            w_p = write_witness(tmp, "ok.json", clean_witness)

            # Backward-compatible positional witness invocation still routes to --check
            proc_pos = run_fmx_tv(str(w_p))
            self.assertEqual(proc_pos.returncode, 2)
            self.assertIn("requires --source", proc_pos.stderr)

            # Clean --source + --c-out + witness -> PASS
            proc_ok = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(w_p))
            self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stderr)
            v_ok = json.loads(proc_ok.stdout)
            self.assertEqual(v_ok["kind"], "source-cross-check")
            self.assertEqual(v_ok["status"], "PASS")

            # Negative 1: tampered C containing fmx_idx_check -> FAIL
            bad_c_idx = tmp / "bad_idx.c"
            bad_c_idx.write_text(clean_c.replace("size_t n = ct_end - 17;", "size_t n = fmx_idx_check(17, wire_len);"), encoding="utf-8")
            proc_idx = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_idx), str(w_p))
            self.assertEqual(proc_idx.returncode, 1)
            self.assertEqual(json.loads(proc_idx.stdout)["failure"]["reason"], "forbiddenTrapInCBody")

            # Negative 2: #define evasion in C -> FAIL
            bad_c_def = tmp / "bad_def.c"
            bad_c_def.write_text("#define sneaky fmx_idx_check\n" + clean_c, encoding="utf-8")
            proc_def = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_def), str(w_p))
            self.assertEqual(proc_def.returncode, 1)
            self.assertEqual(json.loads(proc_def.stdout)["failure"]["reason"], "forbiddenCDefineAlias")

            # Negative 3: indirect (*fp)() call in C -> FAIL
            bad_c_fp = tmp / "bad_fp.c"
            bad_c_fp.write_text(clean_c.replace("memcpy(out, wire + 17, n);", "(*fp)(out, wire, n);"), encoding="utf-8")
            proc_fp = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_fp), str(w_p))
            self.assertEqual(proc_fp.returncode, 1)
            self.assertEqual(json.loads(proc_fp.stdout)["failure"]["reason"], "indirectFnPtrCall")

            # Negative 4: omitted @flatten function in .fmx -> FAIL
            bad_fmx_omit = tmp / "omit.fmx"
            bad_fmx_omit.write_text(clean_fmx + "@flatten\nfn secret_hot(in x: Slice<u8>) -> i64 { return 0; }\n", encoding="utf-8")
            proc_omit = run_fmx_tv("--source", str(bad_fmx_omit), "--c-out", str(c_p), str(w_p))
            self.assertEqual(proc_omit.returncode, 1)
            self.assertEqual(json.loads(proc_omit.stdout)["failure"]["reason"], "omittedFlattenFnInWitness")

            # Negative 5: inout downgraded to in in witness -> FAIL
            downgraded = json.loads(json.dumps(clean_witness))
            downgraded["functions"][0]["paramModes"][1] = "in"
            w_down = write_witness(tmp, "downgraded.json", downgraded)
            proc_down = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(w_down))
            self.assertEqual(proc_down.returncode, 1)
            self.assertEqual(json.loads(proc_down.stdout)["failure"]["reason"], "paramModeMismatch")

            # Positive: exact emit_c23.fmx FMX_LINK_NAME(sym) preamble macro -> PASS
            c_link_name = tmp / "ok_link_name.c"
            c_link_name.write_text(
                "#include <stdint.h>\n"
                "#define FMX_LINK_NAME(sym) __asm__(sym)\n"
                + clean_c,
                encoding="utf-8",
            )
            proc_ln = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_link_name), str(w_p))
            self.assertEqual(proc_ln.returncode, 0, msg=proc_ln.stdout + proc_ln.stderr)
            self.assertEqual(json.loads(proc_ln.stdout)["status"], "PASS")

            # Positive: spacing variation on exact FMX_LINK_NAME(sym) preamble macro -> PASS
            c_link_name_sp = tmp / "ok_link_name_sp.c"
            c_link_name_sp.write_text(
                "#define FMX_LINK_NAME( sym )   __asm__( sym )\n" + clean_c,
                encoding="utf-8",
            )
            proc_ln_sp = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_link_name_sp), str(w_p))
            self.assertEqual(proc_ln_sp.returncode, 0, msg=proc_ln_sp.stdout + proc_ln_sp.stderr)
            self.assertEqual(json.loads(proc_ln_sp.stdout)["status"], "PASS")

            # Negative 6: non-whitelisted #define EVIL_ASM(sym) __asm__(sym) -> FAIL
            bad_c_evil_asm = tmp / "bad_evil_asm.c"
            bad_c_evil_asm.write_text("#define EVIL_ASM(sym) __asm__(sym)\n" + clean_c, encoding="utf-8")
            proc_evil_asm = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_evil_asm), str(w_p))
            self.assertEqual(proc_evil_asm.returncode, 1)
            v_evil = json.loads(proc_evil_asm.stdout)
            self.assertEqual(v_evil["failure"]["reason"], "forbiddenCDefineAlias")
            self.assertEqual(v_evil["failure"]["macro"], "EVIL_ASM")
            self.assertEqual(v_evil["failure"]["target"], "__asm__")

            # Negative 7: FMX_LINK_NAME with extra payload tokens -> FAIL
            bad_c_ln_payload = tmp / "bad_ln_payload.c"
            bad_c_ln_payload.write_text("#define FMX_LINK_NAME(sym) __asm__(sym) + 1\n" + clean_c, encoding="utf-8")
            proc_ln_payload = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_ln_payload), str(w_p))
            self.assertEqual(proc_ln_payload.returncode, 1)
            v_ln_payload = json.loads(proc_ln_payload.stdout)
            self.assertEqual(v_ln_payload["failure"]["reason"], "forbiddenCDefineAlias")
            self.assertEqual(v_ln_payload["failure"]["macro"], "FMX_LINK_NAME")
            self.assertEqual(v_ln_payload["failure"]["target"], "__asm__")

            # Negative 8: FMX_LINK_NAME with appended trap statement -> FAIL
            bad_c_ln_trap = tmp / "bad_ln_trap.c"
            bad_c_ln_trap.write_text(
                "#define FMX_LINK_NAME(sym) __asm__(sym); fermix_trap(1)\n" + clean_c,
                encoding="utf-8",
            )
            proc_ln_trap = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_ln_trap), str(w_p))
            self.assertEqual(proc_ln_trap.returncode, 1)
            v_ln_trap = json.loads(proc_ln_trap.stdout)
            self.assertEqual(v_ln_trap["failure"]["reason"], "forbiddenCDefineAlias")
            self.assertEqual(v_ln_trap["failure"]["macro"], "FMX_LINK_NAME")
            self.assertEqual(v_ln_trap["failure"]["target"], "__asm__")

            # Positive: exact emit_expr.fmx hosted FMX_TRAP / FMX_TRAP_MSG / FMX_UNREACHABLE preamble -> PASS
            c_trap_hosted = tmp / "ok_trap_hosted.c"
            c_trap_hosted.write_text(
                '#define FMX_TRAP(code) do { fprintf(stderr, "FERMIX TRAP: code %d\n", (int)(code)); fflush(stderr); abort(); } while (0)\n'
                '#define FMX_TRAP_MSG(code, msg) do { (void)(code); fprintf(stderr, "%s\n", (msg)); fflush(stderr); abort(); } while (0)\n'
                '#define FMX_UNREACHABLE() FMX_TRAP(FMX_TRAP_UNREACHABLE)\n'
                + clean_c,
                encoding="utf-8",
            )
            proc_th = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_trap_hosted), str(w_p))
            self.assertEqual(proc_th.returncode, 0, msg=proc_th.stdout + proc_th.stderr)
            self.assertEqual(json.loads(proc_th.stdout)["status"], "PASS")

            # Positive: exact emit_expr.fmx freestanding FMX_TRAP / FMX_TRAP_MSG preamble -> PASS
            c_trap_fs = tmp / "ok_trap_fs.c"
            c_trap_fs.write_text(
                '#define FMX_TRAP(code) do { fermix_trap((uint32_t)(code)); for (;;) {} } while (0)\n'
                '#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n'
                + clean_c,
                encoding="utf-8",
            )
            proc_tfs = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_trap_fs), str(w_p))
            self.assertEqual(proc_tfs.returncode, 0, msg=proc_tfs.stdout + proc_tfs.stderr)
            self.assertEqual(json.loads(proc_tfs.stdout)["status"], "PASS")

            # Negative 9: FMX_TRAP invoked inside @flatten body -> FAIL
            bad_c_trap_body = tmp / "bad_trap_body.c"
            bad_c_trap_body.write_text(
                '#define FMX_TRAP(code) do { fermix_trap((uint32_t)(code)); for (;;) {} } while (0)\n'
                + clean_c.replace("return 0;", "FMX_TRAP(1); return 0;"),
                encoding="utf-8",
            )
            proc_tb = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_trap_body), str(w_p))
            self.assertEqual(proc_tb.returncode, 1)
            v_tb = json.loads(proc_tb.stdout)
            self.assertEqual(v_tb["failure"]["reason"], "forbiddenTrapInCBody")
            self.assertEqual(v_tb["failure"]["ident"], "FMX_TRAP")

            # Negative 10: non-whitelisted macro aliasing FMX_TRAP -> FAIL
            bad_c_evil_trap = tmp / "bad_evil_trap.c"
            bad_c_evil_trap.write_text("#define EVIL_TRAP(c) FMX_TRAP(c)\n" + clean_c, encoding="utf-8")
            proc_et = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_evil_trap), str(w_p))
            self.assertEqual(proc_et.returncode, 1)
            v_et = json.loads(proc_et.stdout)
            self.assertEqual(v_et["failure"]["reason"], "forbiddenCDefineAlias")
            self.assertEqual(v_et["failure"]["macro"], "EVIL_TRAP")
            self.assertEqual(v_et["failure"]["target"], "FMX_TRAP")

            # Positive: exact emit_expr_types.fmx FMX_DEFINE_VOLATILE_RW preamble macro -> PASS
            vol_rw_macro = (
                "#define FMX_DEFINE_VOLATILE_RW(TAG, T, ALIGN) \\\n"
                "FMX_MAYBE_UNUSED static FMX_INLINE T fmx_vol_read_##TAG(const volatile void *p) { \\\n"
                "    T v; \\\n"
                "    if (FMX_UNLIKELY((((uintptr_t)p) & ((uintptr_t)(ALIGN) - 1u)) != 0u)) { FMX_TRAP(FMX_TRAP_CONTRACT); } \\\n"
                "    FMX_MMIO_BARRIER(); \\\n"
                "    v = *(const volatile T *)p; \\\n"
                "    FMX_MMIO_BARRIER(); \\\n"
                "    return v; \\\n"
                "} \\\n"
                "FMX_MAYBE_UNUSED static FMX_INLINE void fmx_vol_write_##TAG(volatile void *p, T v) { \\\n"
                "    if (FMX_UNLIKELY((((uintptr_t)p) & ((uintptr_t)(ALIGN) - 1u)) != 0u)) { FMX_TRAP(FMX_TRAP_CONTRACT); } \\\n"
                "    FMX_MMIO_BARRIER(); \\\n"
                "    *(volatile T *)p = v; \\\n"
                "    FMX_MMIO_BARRIER(); \\\n"
                "}\n"
            )
            c_vol_rw = tmp / "ok_vol_rw.c"
            c_vol_rw.write_text(vol_rw_macro + clean_c, encoding="utf-8")
            proc_vrw = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_vol_rw), str(w_p))
            self.assertEqual(proc_vrw.returncode, 0, msg=proc_vrw.stdout + proc_vrw.stderr)
            self.assertEqual(json.loads(proc_vrw.stdout)["status"], "PASS")

            # Negative 11: tampered FMX_DEFINE_VOLATILE_RW with extra payload -> FAIL
            bad_c_vol_rw = tmp / "bad_vol_rw.c"
            bad_c_vol_rw.write_text(
                vol_rw_macro.replace("FMX_MMIO_BARRIER(); \\\n}", "FMX_MMIO_BARRIER(); \\\n    fermix_trap(1); \\\n}") + clean_c,
                encoding="utf-8",
            )
            proc_bvrw = run_fmx_tv("--source", str(fmx_p), "--c-out", str(bad_c_vol_rw), str(w_p))
            self.assertEqual(proc_bvrw.returncode, 1)
            v_bvrw = json.loads(proc_bvrw.stdout)
            self.assertEqual(v_bvrw["failure"]["reason"], "forbiddenCDefineAlias")
            self.assertEqual(v_bvrw["failure"]["macro"], "FMX_DEFINE_VOLATILE_RW")
            self.assertEqual(v_bvrw["failure"]["target"], "FMX_TRAP")

            # Positive: bracket-generic helper fn mix_pair[T: Copy, U](...) monomorphized as mix_pair__i64 -> PASS
            fmx_gen = tmp / "ok_gen.fmx"
            fmx_gen.write_text(
                "fn mix_pair[T: Copy, U](a: T, b: T) -> T { return a + b; }\n"
                "@flatten\n"
                "fn use_mix(x: i64) -> i64 { if x > 0 { return mix_pair.[i64](x, x); } return 0; }\n",
                encoding="utf-8",
            )
            c_gen = tmp / "ok_gen.c"
            c_gen.write_text(
                "static inline int64_t mix_pair__i64(int64_t a, int64_t b) { return a + b; }\n"
                "int64_t use_mix(int64_t x) { if (x > 0) { return mix_pair__i64(x, x); } return 0; }\n",
                encoding="utf-8",
            )
            w_gen = tmp / "ok_gen.json"
            w_gen.write_text(
                json.dumps({
                    "schema": "fmx-tv-v3",
                    "kind": "source-cross-check",
                    "source": "ok_gen.fmx",
                    "functions": [{
                        "name": "use_mix",
                        "flattenAnnotated": True,
                        "paramModes": ["byVal"],
                        "guardCount": 1,
                        "deferCount": 0,
                        "returnCount": 2,
                    }],
                }),
                encoding="utf-8",
            )
            proc_gen = run_fmx_tv("--source", str(fmx_gen), "--c-out", str(c_gen), str(w_gen))
            self.assertEqual(proc_gen.returncode, 0, msg=proc_gen.stdout + proc_gen.stderr)
            self.assertEqual(json.loads(proc_gen.stdout)["status"], "PASS")

            # Negative 11: extern "C" fn evil_ext(...) prototype must NOT allow evil_ext__i64 -> FAIL
            fmx_ext = tmp / "bad_ext.fmx"
            fmx_ext.write_text(
                'extern "C" fn evil_ext(x: i64) -> i64;\n'
                "@flatten\n"
                "fn use_mix(x: i64) -> i64 { if x > 0 { return x; } return 0; }\n",
                encoding="utf-8",
            )
            c_ext = tmp / "bad_ext.c"
            c_ext.write_text(
                "extern int64_t evil_ext__i64(int64_t x);\n"
                "int64_t use_mix(int64_t x) { if (x > 0) { return evil_ext__i64(x); } return 0; }\n",
                encoding="utf-8",
            )
            proc_ext = run_fmx_tv("--source", str(fmx_ext), "--c-out", str(c_ext), str(w_gen))
            self.assertEqual(proc_ext.returncode, 1)
            v_ext = json.loads(proc_ext.stdout)
            self.assertEqual(v_ext["failure"]["reason"], "undeclaredRawFfiCall")
            self.assertEqual(v_ext["failure"]["callee"], "evil_ext__i64")

            # Missing --c-out -> exit code 2
            proc_missing = run_fmx_tv("--source", str(fmx_p), str(w_p))
            self.assertEqual(proc_missing.returncode, 2)

    def test_v3_crosscheck_param_modes_and_mistyped_optional_fields(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            fmx_p = tmp / "modes.fmx"
            c_p = tmp / "modes.c"
            fmx_p.write_text(
                "@flatten\n"
                "fn take(in a: Slice<u8>, inout b: Slice<u8>, n: usize) -> i64 {\n"
                "    if 1 <= n {\n"
                "        return 0;\n"
                "    }\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            c_p.write_text(
                "#include <stdint.h>\n"
                "int64_t take(const uint8_t * restrict a, uint8_t * restrict b, size_t n) {\n"
                "    if (1 <= n) {\n"
                "        return 0;\n"
                "    }\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            witness = {
                "schema": "fmx-tv-v3",
                "kind": "source-cross-check",
                "source": "modes.fmx",
                "functions": [
                    {
                        "name": "take",
                        "flattenAnnotated": True,
                        "paramModes": ["in", "inout", "byVal"],
                        "guardCount": 1,
                        "deferCount": 0,
                        "returnCount": 2,
                    }
                ],
            }
            w_p = write_witness(tmp, "modes.json", witness)
            proc_ok = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(w_p))
            self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stdout + proc_ok.stderr)
            self.assertEqual(json.loads(proc_ok.stdout)["status"], "PASS")

            # paramModes must actually be decoded (not silently ignored)
            mismatched = json.loads(json.dumps(witness))
            mismatched["functions"][0]["paramModes"] = ["in", "in", "byVal"]
            bad_modes_p = write_witness(tmp, "bad_modes.json", mismatched)
            proc_bad = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(bad_modes_p))
            self.assertEqual(proc_bad.returncode, 1)
            self.assertEqual(json.loads(proc_bad.stdout)["failure"]["reason"], "paramModeMismatch")

            invalid_mode = json.loads(json.dumps(witness))
            invalid_mode["functions"][0]["paramModes"] = ["in", "bogus", "byVal"]
            bad_mode_p = write_witness(tmp, "invalid_modes.json", invalid_mode)
            proc_invalid = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(bad_mode_p))
            self.assertEqual(proc_invalid.returncode, 2)
            self.assertIn("invalid borrow-slice param mode", proc_invalid.stderr)

            # Mistyped optional fields must be rejected instead of silently ignored
            mistyped = [
                ("flattenAnnotated", "true"),
                ("guardCount", "1"),
                ("guardCount", -1),
                ("deferCount", "0"),
                ("returnCount", "2"),
                ("topIntervalCount", "0"),
            ]
            for idx, (key, value) in enumerate(mistyped):
                with self.subTest(key=key, value=value):
                    bad = json.loads(json.dumps(witness))
                    bad["functions"][0][key] = value
                    bad_p = write_witness(tmp, f"mistyped_{idx}.json", bad)
                    proc = run_fmx_tv("--source", str(fmx_p), "--c-out", str(c_p), str(bad_p))
                    self.assertEqual(proc.returncode, 2)
                    self.assertIn(key, proc.stderr)

    def test_v3_subk_bce_vsetvl_u64_bounds(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            base = {
                "schema": "fmx-tv-v3",
                "kind": "subk-bce",
                "source": "vsetvl_bounds.fmx",
                "windowChecks": [],
                "vsetvlChecks": [
                    {"name": "v", "rem": 16, "maxVl": 8, "emittedVl": 8},
                ],
            }
            ok_p = write_witness(tmp, "vsetvl_ok.json", base)
            proc_ok = run_fmx_tv("--check", str(ok_p))
            self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stderr)

            edge = json.loads(json.dumps(base))
            edge["vsetvlChecks"][0]["rem"] = 2**64 - 1
            edge["vsetvlChecks"][0]["maxVl"] = 2**64 - 1
            edge["vsetvlChecks"][0]["emittedVl"] = 2**64 - 1
            edge_p = write_witness(tmp, "vsetvl_edge.json", edge)
            proc_edge = run_fmx_tv("--check", str(edge_p))
            self.assertEqual(proc_edge.returncode, 0, msg=proc_edge.stderr)

            for field in ("rem", "maxVl"):
                with self.subTest(field=field):
                    overflow = json.loads(json.dumps(base))
                    overflow["vsetvlChecks"][0][field] = 2**64
                    over_p = write_witness(tmp, f"vsetvl_over_{field}.json", overflow)
                    proc_over = run_fmx_tv("--check", str(over_p))
                    self.assertEqual(proc_over.returncode, 2)
                    self.assertIn(field, proc_over.stderr)
                    self.assertIn("u64", proc_over.stderr)

    def test_check_v3_crosscheck_unsigned_sub_lower_bounds_26(self) -> None:
        """Regression tests for fermix-formal#26 (Bug #8): unsigned subtraction lower-bound audit."""
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            flatten_witness = {
                "schema": "fmx-tv-v3",
                "kind": "flatten-audit",
                "source": "bug8_pkt.fmx",
                "functions": [
                    {
                        "name": "parse_pkt",
                        "flattenAnnotated": True,
                        "escapeMax": "NoEscape",
                        "aliasingDisjoint": True,
                        "indirectCallCount": 0,
                        "topIntervalCount": 0,
                        "residualAssertCount": 0,
                        "effectMask": 0,
                        "symbols": [{"name": "total_len", "escape": "NoEscape"}],
                    }
                ],
            }
            w_p = write_witness(tmp, "flatten_ok_claim.json", flatten_witness)
            c_out = tmp / "pkt.c"
            c_out.write_text(
                "uint8_t parse_pkt(const Packet * restrict pkt, size_t total_len) {\n"
                "    if (total_len > pkt->length || total_len > 64) { return 0; }\n"
                "    return pkt->data[total_len - 1];\n"
                "}\n",
                encoding="utf-8",
            )

            # Negative 1 (Bug #8): missing total_len >= 1 guard on pkt.data[total_len - 1] -> REJECT
            neg_fmx = tmp / "bug8_missing.fmx"
            neg_fmx.write_text(
                "@flatten\n"
                "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n"
                "    if total_len > pkt.length || total_len > 64 { return 0; }\n"
                "    return pkt.data[total_len - 1];\n"
                "}\n",
                encoding="utf-8",
            )
            proc_neg = run_fmx_tv("--source", str(neg_fmx), "--c-out", str(c_out), str(w_p))
            self.assertEqual(proc_neg.returncode, 1, msg=proc_neg.stdout + proc_neg.stderr)
            v_neg = json.loads(proc_neg.stdout)
            self.assertEqual(v_neg["status"], "FAIL")
            self.assertEqual(v_neg["failure"]["reason"], "unguardedUnsignedSubIndex")
            self.assertEqual(v_neg["failure"]["function"], "parse_pkt")
            self.assertEqual(v_neg["failure"]["indexVar"], "total_len")
            self.assertEqual(v_neg["failure"]["subConst"], 1)

            # Negative 2: insufficient lower bound (total_len < 1 does not guard total_len - 2) -> REJECT
            neg_insuff = tmp / "bug8_insuff.fmx"
            neg_insuff.write_text(
                "@flatten\n"
                "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n"
                "    if total_len < 1 || total_len > 64 { return 0; }\n"
                "    return pkt.data[total_len - 2];\n"
                "}\n",
                encoding="utf-8",
            )
            proc_insuff = run_fmx_tv("--source", str(neg_insuff), "--c-out", str(c_out), str(w_p))
            self.assertEqual(proc_insuff.returncode, 1)
            v_insuff = json.loads(proc_insuff.stdout)
            self.assertEqual(v_insuff["failure"]["reason"], "unguardedUnsignedSubIndex")
            self.assertEqual(v_insuff["failure"]["subConst"], 2)

            # Positive 1: early-exit guard `if total_len < 1 || ... { return 0; }` -> PASS
            pos_early = tmp / "bug8_early_exit.fmx"
            pos_early.write_text(
                "@flatten\n"
                "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n"
                "    if total_len < 1 || total_len > pkt.length || total_len > 64 { return 0; }\n"
                "    return pkt.data[total_len - 1];\n"
                "}\n",
                encoding="utf-8",
            )
            proc_early = run_fmx_tv("--source", str(pos_early), "--c-out", str(c_out), str(w_p))
            self.assertEqual(proc_early.returncode, 0, msg=proc_early.stdout + proc_early.stderr)
            self.assertEqual(json.loads(proc_early.stdout)["status"], "PASS")

            # Positive 2: early-exit `if total_len <= 0 { return 0; }` -> PASS
            pos_le0 = tmp / "bug8_le0.fmx"
            pos_le0.write_text(
                "@flatten\n"
                "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n"
                "    if total_len <= 0 || total_len > 64 { return 0; }\n"
                "    return pkt.data[total_len - 1];\n"
                "}\n",
                encoding="utf-8",
            )
            proc_le0 = run_fmx_tv("--source", str(pos_le0), "--c-out", str(c_out), str(w_p))
            self.assertEqual(proc_le0.returncode, 0, msg=proc_le0.stdout + proc_le0.stderr)
            self.assertEqual(json.loads(proc_le0.stdout)["status"], "PASS")

            # Positive 3: positive branch guard `if total_len >= 1 && total_len <= 64 { ... }` -> PASS
            pos_branch = tmp / "bug8_branch.fmx"
            pos_branch.write_text(
                "@flatten\n"
                "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n"
                "    if total_len >= 1 && total_len <= 64 { return pkt.data[total_len - 1]; }\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            c_branch = tmp / "pkt_branch.c"
            c_branch.write_text(
                "uint8_t parse_pkt(const Packet * restrict pkt, size_t total_len) {\n"
                "    if (total_len >= 1 && total_len <= 64) { return pkt->data[total_len - 1]; }\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            proc_branch = run_fmx_tv("--source", str(pos_branch), "--c-out", str(c_branch), str(w_p))
            self.assertEqual(proc_branch.returncode, 0, msg=proc_branch.stdout + proc_branch.stderr)
            self.assertEqual(json.loads(proc_branch.stdout)["status"], "PASS")



    def test_emit_payload_enum_abi_vectors(self) -> None:
        proc = run_fmx_tv("--emit-payload-enum-abi-vectors")
        self.assertEqual(proc.returncode, 0, msg=f"stderr:\n{proc.stderr}")
        data = json.loads(proc.stdout)
        self.assertEqual(data["schema"], "fmx-payload-enum-abi-vectors-v1")
        self.assertEqual(data["source_module"], "FermixFormal.AbiClassifier")
        by_name = {v["name"]: v for v in data["vectors"]}
        self.assertEqual(set(by_name.keys()), {"ResultU64Err", "FloatPayloadEnum", "LargeShapeEnum"})
        self.assertEqual(by_name["FloatPayloadEnum"]["total_size"], 16)
        self.assertEqual(by_name["FloatPayloadEnum"]["sysv_eb0"], "integer")
        self.assertEqual(by_name["FloatPayloadEnum"]["sysv_eb1"], "sse")
        self.assertEqual(by_name["LargeShapeEnum"]["total_size"], 24)
        self.assertEqual(by_name["LargeShapeEnum"]["sysv_eb0"], "memory")

    def test_v3_native_ret_slot_closure_effect_and_subk_bce_witnesses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            # 1. native-ret-slot positive & negative
            ret_ok = {
                "schema": "fmx-tv-v3",
                "kind": "native-ret-slot",
                "source": "ret_slot_ok.fmx",
                "functions": [{
                    "name": "mk24_chain",
                    "retSlot": {"offset": 0, "size": 32},
                    "argSlots": [{"offset": 32, "size": 16}],
                    "subsequentSlots": [{"offset": 32, "size": 32}],
                    "tempBytesAfterRestore": 32,
                    "maxTempBytes": 64,
                }],
            }
            p1 = write_witness(tmp, "ret_ok.json", ret_ok)
            r1 = run_fmx_tv("--check", str(p1))
            self.assertEqual(r1.returncode, 0, msg=r1.stderr)
            self.assertEqual(json.loads(r1.stdout)["status"], "PASS")

            ret_bad = {
                "schema": "fmx-tv-v3",
                "kind": "native-ret-slot",
                "source": "ret_slot_bad.fmx",
                "functions": [{
                    "name": "mk24_buggy",
                    "retSlot": {"offset": 0, "size": 32},
                    "argSlots": [{"offset": 32, "size": 16}],
                    "subsequentSlots": [{"offset": 0, "size": 32}],
                    "tempBytesAfterRestore": 0,
                    "maxTempBytes": 48,
                }],
            }
            p2 = write_witness(tmp, "ret_bad.json", ret_bad)
            r2 = run_fmx_tv("--check", str(p2))
            self.assertEqual(r2.returncode, 1)
            self.assertEqual(json.loads(r2.stdout)["failure"]["reason"], "retSlotNotLive")

            # 2. closure-effect-scope positive & negative
            cl_ok = {
                "schema": "fmx-tv-v3",
                "kind": "closure-effect-scope",
                "source": "cl_ok.fmx",
                "functions": [{
                    "name": "outer_infallible",
                    "enclosingErrTy": None,
                    "expr": {
                        "op": "closureLit",
                        "clErrTy": 1,
                        "bodyKind": "expr",
                        "body": {"op": "tryProp", "errTy": 1, "inner": {"op": "val", "val": 7}},
                    },
                }],
            }
            p3 = write_witness(tmp, "cl_ok.json", cl_ok)
            r3 = run_fmx_tv("--check", str(p3))
            self.assertEqual(r3.returncode, 0, msg=r3.stderr)
            self.assertEqual(json.loads(r3.stdout)["status"], "PASS")

            cl_bad = {
                "schema": "fmx-tv-v3",
                "kind": "closure-effect-scope",
                "source": "cl_bad.fmx",
                "functions": [{
                    "name": "outer_fallible_leaking",
                    "enclosingErrTy": 1,
                    "expr": {
                        "op": "closureLit",
                        "clErrTy": None,
                        "bodyKind": "block",
                        "body": {"op": "tryProp", "errTy": 1, "inner": {"op": "val", "val": 7}},
                    },
                }],
            }
            p4 = write_witness(tmp, "cl_bad.json", cl_bad)
            r4 = run_fmx_tv("--check", str(p4))
            self.assertEqual(r4.returncode, 1)
            self.assertEqual(json.loads(r4.stdout)["failure"]["reason"], "effectScopeViolation")

            # 3. subk-bce positive & negative
            subk_ok = {
                "schema": "fmx-tv-v3",
                "kind": "subk-bce",
                "source": "subk_ok.fmx",
                "windowChecks": [
                    {"name": "w1", "idx": 6, "len": 10, "k": 4, "strict": False, "elided": True},
                ],
                "vsetvlChecks": [
                    {"name": "v1", "rem": 9223372036854775813, "maxVl": 16, "emittedVl": 16},
                ],
            }
            p5 = write_witness(tmp, "subk_ok.json", subk_ok)
            r5 = run_fmx_tv("--check", str(p5))
            self.assertEqual(r5.returncode, 0, msg=r5.stderr)
            self.assertEqual(json.loads(r5.stdout)["status"], "PASS")

            subk_bad = {
                "schema": "fmx-tv-v3",
                "kind": "subk-bce",
                "source": "subk_bad.fmx",
                "windowChecks": [
                    {"name": "underflow", "idx": 0, "len": 0, "k": 1, "strict": True, "elided": True},
                ],
                "vsetvlChecks": [],
            }
            p6 = write_witness(tmp, "subk_bad.json", subk_bad)
            r6 = run_fmx_tv("--check", str(p6))
            self.assertEqual(r6.returncode, 1)
            self.assertEqual(json.loads(r6.stdout)["failure"]["reason"], "windowUnderflowElided")


if __name__ == "__main__":
    unittest.main()
