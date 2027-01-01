"""Comprehensive unit tests for hardened `scripts/verify_emitted_lean.py` (P0-5)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


verifier = load_module("verify_emitted_lean_hardened", ROOT / "scripts" / "verify_emitted_lean.py")
HEADER = f"{verifier.SCHEMA_MARKER}\n"


class VerifyEmittedLeanHardeningTests(unittest.TestCase):
    def _write(self, td: str, name: str, body: str) -> Path:
        path = Path(td) / name
        path.write_text(HEADER + body, encoding="utf-8")
        return path

    def _run(
        self,
        path: Path,
        *,
        returncode: int = 0,
        stdout: str = "'obligation_0' does not depend on any axioms\n",
        stderr: str = "",
    ) -> tuple[int, str, str, Any]:
        out_buf = io.StringIO()
        err_buf = io.StringIO()
        proc = SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr)
        with (
            mock.patch.object(verifier.subprocess, "run", return_value=proc) as run_mock,
            contextlib.redirect_stdout(out_buf),
            contextlib.redirect_stderr(err_buf),
        ):
            code = int(verifier.verify_file(path))
        return code, out_buf.getvalue(), err_buf.getvalue(), run_mock

    def test_clean_positive_single_theorem(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                td,
                "ok.lean",
                "def add_one (n : Nat) : Nat := n + 1\n"
                "theorem obligation_0 (n : Nat) : add_one n = n + 1 := rfl\n"
                "#print axioms obligation_0\n",
            )
            code, out, err, run_mock = self._run(
                path,
                stdout="'obligation_0' depends on axioms: [propext, Quot.sound, Classical.choice]\n",
            )
            self.assertEqual(code, 0, err)
            self.assertIn("verify_emitted_lean: OK", out)
            run_mock.assert_called_once()

    def test_clean_positive_multiple_theorems_and_lemma(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                td,
                "multi_ok.lean",
                "theorem t1 : True := trivial\n"
                "lemma t2 : 1 = 1 := rfl\n"
                "#print axioms t1\n"
                "#print axioms t2\n",
            )
            code, _, err, run_mock = self._run(
                path,
                stdout=(
                    "'t1' does not depend on any axioms\n"
                    "'t2' depends on axioms: [propext]\n"
                ),
            )
            self.assertEqual(code, 0, err)
            run_mock.assert_called_once()

    def test_inline_axiom_contexts_rejected(self) -> None:
        cases = {
            "where_axiom": "def f : Nat := 1 where axiom cheat : False\n",
            "mutual_axiom": "mutual axiom cheat : False end\n",
            "rparen_axiom": "def g (x : Nat) := (x) axiom cheat : False\n",
            "rbracket_axiom": "@[simp] axiom cheat : False\n",
            "semicolon_axiom": "def h := 0; axiom cheat : False\n",
        }
        for name, snippet in cases.items():
            with self.subTest(case=name), tempfile.TemporaryDirectory() as td:
                path = self._write(td, f"{name}.lean", snippet + "theorem t : True := trivial\n")
                code, _, _, run_mock = self._run(path, stdout="'t' does not depend on any axioms\n")
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

    def test_forbidden_escape_hatches_rejected(self) -> None:
        cases = {
            "partial_def": "partial def loop (n : Nat) : Nat := loop (n + 1)\n",
            "unsafe_def": "unsafe def bad : Nat := 0\n",
            "opaque_decl": "opaque secret : Nat\n",
            "implemented_by": "@[implemented_by Nat.succ] def fake (n : Nat) : Nat := n\n",
            "extern_attr": '@[extern "c_evil"] def evil : Nat := 0\n',
            "run_cmd": "run_cmd IO.println \"spoof\"\n",
            "elab_decl": "elab \"foo\" : command => pure ()\n",
            "macro_decl": "macro \"my_true\" : term => `(True)\n",
            "syntax_decl": "syntax \"bar\" : term\n",
            "initialize_decl": "initialize myRef : Unit := ()\n",
            "builtin_initialize_decl": "builtin_initialize myBuiltin : Unit := ()\n",
            "meta_import": "meta import Lean\n",
            "eval_directive": "#eval IO.println \"spoof\"\n",
            "sorry_kw": "theorem t : False := by sorry\n",
            "admit_kw": "theorem t : False := by admit\n",
            "native_decide_kw": "theorem t : 1 = 1 := by native_decide\n",
        }
        for name, snippet in cases.items():
            with self.subTest(case=name), tempfile.TemporaryDirectory() as td:
                path = self._write(td, f"{name}.lean", snippet)
                code, _, _, run_mock = self._run(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

    def test_missing_print_axioms_on_second_theorem_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                td,
                "missing_second.lean",
                "theorem first_thm : True := trivial\n"
                "theorem second_thm : True := trivial\n"
                "#print axioms first_thm\n",
            )
            code, _, err, run_mock = self._run(
                path,
                stdout="'first_thm' does not depend on any axioms\n",
            )
            self.assertEqual(code, 1)
            self.assertIn("second_thm", err)
            run_mock.assert_called_once()

    def test_disallowed_axioms_in_output_rejected(self) -> None:
        bad_outputs = {
            "of_reduce_bool": "'obligation_0' depends on axioms: [propext, Lean.ofReduceBool]\n",
            "trust_compiler": "'obligation_0' depends on axioms: [Lean.trustCompiler]\n",
            "sorry_ax": "'obligation_0' depends on axioms: [sorryAx]\n",
            "custom_ax": "'obligation_0' depends on axioms: [myCustomEvilAxiom]\n",
        }
        for name, stdout in bad_outputs.items():
            with self.subTest(case=name), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    td,
                    f"{name}.lean",
                    "theorem obligation_0 : True := trivial\n#print axioms obligation_0\n",
                )
                code, _, _, _ = self._run(path, stdout=stdout)
                self.assertEqual(code, 1)

    def test_forbidden_tokens_in_comments_and_strings_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                td,
                "safe_comments.lean",
                "-- partial unsafe opaque implemented_by extern run_cmd elab macro syntax initialize builtin_initialize meta import\n"
                "/- where axiom cheat : False -/\n"
                'def note := "sorry admit native_decide #eval"\n'
                "theorem obligation_0 : True := trivial\n"
                "#print axioms obligation_0\n",
            )
            code, _, err, _ = self._run(path)
            self.assertEqual(code, 0, err)


if __name__ == "__main__":
    unittest.main()
