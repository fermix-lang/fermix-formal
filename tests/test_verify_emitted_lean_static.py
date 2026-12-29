"""Offline static-guard tests for `scripts/verify_emitted_lean.py` (Lean mocked)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import socket
import sys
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


verifier = load_module("verify_emitted_lean", ROOT / "scripts" / "verify_emitted_lean.py")


class StripAndMarkerTests(unittest.TestCase):
    def setUp(self) -> None:
        allowed = set(verifier.ALLOWED_AXIOMS)
        self.assertEqual(allowed, {"propext", "Quot.sound", "Classical.choice"})
        self.assertEqual(
            verifier.SCHEMA_MARKER,
            "-- fermix1 emit-lean schema: fmx-lean-v1",
        )

    def test_strip_comments_removes_line_and_nested_block_content(self) -> None:
        src = (
            "-- sorry admit native_decide\n"
            "theorem t : True := trivial\n"
            "/- outer /- inner sorry -/ tail -/\n"
            "def ok := 1 -- axiom\n"
        )
        stripped = verifier.strip_comments(src)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("admit", stripped)
        self.assertNotIn("native_decide", stripped)
        self.assertNotIn("axiom", stripped)
        self.assertNotIn("outer", stripped)
        self.assertNotIn("inner", stripped)
        self.assertNotIn("tail", stripped)
        self.assertNotIn("-/", stripped)
        self.assertIn("theorem t", stripped)
        self.assertIn("def ok", stripped)

    def test_strip_comments_handles_deep_nesting_strings_and_line_numbers(self) -> None:
        src = (
            "/- a\n"
            "   /- b /- c sorry -/ d -/\n"
            "   e -- still inside block\n"
            "   f -/ def after_nested := 1\n"
            'def s1 := "/- not a comment"\n'
            'def s2 := "escaped \\" /- still string"\n'
            'def s3 := "backslash \\\\" /- real comment -/\n'
            "-- /- line comment does not open block\n"
            "theorem kept : True := trivial\n"
        )
        stripped = verifier.strip_comments(src)
        for leaked in ("sorry", "still inside block", "not a comment", "still string", "real comment"):
            self.assertNotIn(leaked, stripped)
        self.assertIn("def after_nested := 1", stripped)
        self.assertIn("def s1 :=", stripped)
        self.assertIn("def s2 :=", stripped)
        self.assertIn("def s3 :=", stripped)
        self.assertIn("theorem kept : True := trivial", stripped)
        self.assertEqual(stripped.count("\n"), src.count("\n"))

    def test_strip_comments_handles_identifier_primes_and_escaped_chars(self) -> None:
        src = (
            "def f (x' foo' y' : Nat) := x' + y'\n"
            "def g (y' : Char) := '\"'\n"
            "def c1 := '\\''\n"
            "def c2 := '\\\\'\n"
            "def c3 := '\\\"'\n"
            "def c4 := '\\n'\n"
            "def c5 := '\\x41'\n"
            "def c6 := '\\u0022'\n"
            "def c7 := '\\u{22}'\n"
            "axiom cheat : False\n"
        )
        stripped = verifier.strip_comments(src)
        self.assertIn("def f (x' foo' y' : Nat) := x' + y'", stripped)
        self.assertIn("def g (y' : Char) := ''", stripped)
        for i in range(1, 8):
            self.assertIn(f"def c{i} := ''", stripped)
        self.assertIn("axiom cheat : False", stripped)
        self.assertEqual(stripped.count("\n"), src.count("\n"))

    def test_strip_comments_handles_raw_strings(self) -> None:
        src = (
            'def r1 := r#"hello \\" /- -- world"#\n'
            'def r2 := r##"inner "# still raw\nline2 /- not comment\nline3"##\n'
            'def foo_r := 1\n'
            'def s := foo_r#" /- comment -/ "#\n'
            "axiom cheat : False\n"
        )
        stripped = verifier.strip_comments(src)
        self.assertIn('def r1 := ""', stripped)
        self.assertIn('def r2 := ""', stripped)
        self.assertNotIn("inner", stripped)
        self.assertNotIn("still raw", stripped)
        self.assertNotIn("not comment", stripped)
        # foo_r#"..."# is attached to identifier, so raw string must NOT trigger;
        # the double-quoted string `" /- comment -/ "` is stripped normally.
        self.assertIn('def s := foo_r#""#', stripped)
        self.assertIn("axiom cheat : False", stripped)
        self.assertEqual(stripped.count("\n"), src.count("\n"))


class VerifyFileStaticTests(unittest.TestCase):
    def _write(self, directory: Path, name: str, content: str) -> Path:
        path = directory / name
        path.write_text(content, encoding="utf-8")
        return path

    def _run_verify(
        self,
        path: Path,
        *,
        returncode: int = 0,
        stdout: str = "'obligation_0' does not depend on any axioms\n",
        stderr: str = "",
    ) -> tuple[int, Any]:
        stdout_buf = io.StringIO()
        stderr_buf = io.StringIO()
        proc = SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr)
        with (
            mock.patch.object(verifier.subprocess, "run", return_value=proc) as run_mock,
            contextlib.redirect_stdout(stdout_buf),
            contextlib.redirect_stderr(stderr_buf),
        ):
            code = int(verifier.verify_file(path))
        return code, run_mock

    def test_valid_emitted_obligation_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "ok.lean",
                f"{verifier.SCHEMA_MARKER}\n"
                "theorem obligation_0 : True := trivial\n"
                "#print axioms obligation_0\n",
            )
            code, run_mock = self._run_verify(path)
            self.assertEqual(code, 0)
            run_mock.assert_called_once()

    def test_missing_marker_rejected_without_lean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(Path(td), "nomarker.lean", "theorem t : True := trivial\n")
            code, run_mock = self._run_verify(path)
            self.assertEqual(code, 1)
            run_mock.assert_not_called()

    def test_forbidden_tokens_and_custom_axiom_rejected(self) -> None:
        for token in ("sorry", "admit", "native_decide"):
            with self.subTest(token=token), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    Path(td),
                    f"bad_{token}.lean",
                    f"{verifier.SCHEMA_MARKER}\n"
                    f"theorem obligation_0 : True := by {token}\n",
                )
                code, run_mock = self._run_verify(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "axiom.lean",
                f"{verifier.SCHEMA_MARKER}\n"
                "axiom cheat : False\n"
                "theorem obligation_0 : True := trivial\n",
            )
            code, run_mock = self._run_verify(path)
            self.assertEqual(code, 1)
            run_mock.assert_not_called()

    def test_char_and_raw_string_axiom_bypass_rejected(self) -> None:
        cases = {
            "char_bypass": "def q : Char := '\"'\naxiom cheat : False\ndef ok := \"hi\"\n",
            "raw_bypass": 'def r := r#"hello " world"#\naxiom cheat : False\n',
        }
        for name, body in cases.items():
            with self.subTest(case=name), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    Path(td),
                    f"{name}.lean",
                    f"{verifier.SCHEMA_MARKER}\n{body}",
                )
                code, run_mock = self._run_verify(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

    def test_axiom_decl_re_modifiers_and_attributes(self) -> None:
        rejected = [
            "unsafe axiom cheat : False\n",
            "public axiom cheat : False\n",
            "scoped axiom cheat : False\n",
            "local axiom cheat : False\n",
            "meta axiom cheat : False\n",
            "private unsafe axiom cheat : False\n",
            "private meta axiom cheat : False\n",
            "open Nat in axiom cheat : False\n",
            "def x := 1; axiom cheat : False\n",
            "@[implemented_by foo] axiom bar : False\n",
            "@[simp] @[implemented_by foo] axiom bar : False\n",
            "@[implemented_by foo]\naxiom bar : False\n",
        ]
        for decl in rejected:
            with self.subTest(decl=decl):
                self.assertIsNotNone(verifier.AXIOM_DECL_RE.search(decl))
            with self.subTest(verify_decl=decl), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    Path(td),
                    "ax_mod.lean",
                    f"{verifier.SCHEMA_MARKER}\n{decl}",
                )
                code, run_mock = self._run_verify(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

        for ok_decl in ("def axiom_count := 1\n", "let axiom1 := 0\n"):
            with self.subTest(ok_decl=ok_decl):
                self.assertIsNone(verifier.AXIOM_DECL_RE.search(ok_decl))
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "axiom_count.lean",
                f"{verifier.SCHEMA_MARKER}\n"
                "def axiom_count := 1\n"
                "theorem obligation_0 : True := trivial\n",
            )
            code, run_mock = self._run_verify(path)
            self.assertEqual(code, 0)
            run_mock.assert_called_once()

    def test_non_line_start_axiom_and_modified_import_rejected(self) -> None:
        bad_snippets = [
            "def ok := 1; axiom cheat : False\n",
            "set_option pp.all true in axiom cheat : False\n",
            "set_option pp.all true in private unsafe axiom cheat : False\n",
            "def ok := 1; @[simp] axiom cheat : False\n",
            "private import Mathlib\n",
            "meta import Lean\n",
            "public meta import Lean\n",
            "def ok := 1; import Mathlib\n",
        ]
        for snippet in bad_snippets:
            with self.subTest(snippet=snippet), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    Path(td),
                    "bypass.lean",
                    f"{verifier.SCHEMA_MARKER}\n{snippet}theorem obligation_0 : True := trivial\n",
                )
                code, run_mock = self._run_verify(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

        safe_body = (
            "-- ; axiom cheat : False\n"
            'def msg := "in axiom cheat; meta import Mathlib"\n'
            "def my_axiom := 1\n"
            "def import_val := 2\n"
            "theorem obligation_0 : True := trivial\n"
        )
        with tempfile.TemporaryDirectory() as td:
            path = self._write(Path(td), "safe.lean", f"{verifier.SCHEMA_MARKER}\n{safe_body}")
            code, run_mock = self._run_verify(path)
            self.assertEqual(code, 0)
            run_mock.assert_called_once()

    def test_import_statement_rejected(self) -> None:
        imports = [
            "import Mathlib\n",
            "public import Lean\n",
            "meta import Lean\n",
            "public meta import Lean\n",
            "private import Lean\n",
            "private meta import Lean\n",
            "import all Lean\n",
        ]
        for stmt in imports:
            with self.subTest(stmt=stmt), tempfile.TemporaryDirectory() as td:
                path = self._write(
                    Path(td),
                    "import.lean",
                    f"{verifier.SCHEMA_MARKER}\n{stmt}",
                )
                code, run_mock = self._run_verify(path)
                self.assertEqual(code, 1)
                run_mock.assert_not_called()

    def test_forbidden_tokens_in_comments_are_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "comments.lean",
                f"{verifier.SCHEMA_MARKER}\n"
                "-- sorry admit native_decide axiom\n"
                "/- sorry admit -/\n"
                "theorem obligation_0 : True := trivial\n",
            )
            code, _ = self._run_verify(path)
            self.assertEqual(code, 0)

    def test_axiom_whitelist_accepts_allowed_and_rejects_extra(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "ax.lean",
                f"{verifier.SCHEMA_MARKER}\n"
                "theorem obligation_0 : True := trivial\n"
                "#print axioms obligation_0\n",
            )
            code, _ = self._run_verify(
                path,
                stdout="'obligation_0' depends on axioms: [propext, Classical.choice]\n",
            )
            self.assertEqual(code, 0)

            code, _ = self._run_verify(
                path,
                stdout="'obligation_0' depends on axioms: [propext, Lean.ofReduceBool]\n",
            )
            self.assertEqual(code, 1)

            code, _ = self._run_verify(path, stdout="'obligation_0' depends on axioms: [sorryAx]\n")
            self.assertEqual(code, 1)

    def test_lean_failure_and_missing_audit_output_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            path = self._write(
                Path(td),
                "audit.lean",
                f"{verifier.SCHEMA_MARKER}\ntheorem obligation_0 : True := trivial\n",
            )
            code, _ = self._run_verify(path, returncode=1, stdout="", stderr="error: bad")
            self.assertEqual(code, 1)

            code, _ = self._run_verify(path, stdout="no audit lines here\n")
            self.assertEqual(code, 1)

    def test_missing_file_and_cli_argc(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            code, run_mock = self._run_verify(Path(td) / "missing.lean")
            self.assertEqual(code, 1)
            run_mock.assert_not_called()

        with (
            mock.patch.object(sys, "argv", ["verify_emitted_lean.py"]),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(int(verifier.main()), 2)

    def test_no_network_required(self) -> None:
        # Keep a guard that this suite never reaches the network.
        with (
            mock.patch.object(socket, "socket", side_effect=AssertionError("network used")),
            tempfile.TemporaryDirectory() as td,
        ):
            path = self._write(
                Path(td),
                "offline.lean",
                f"{verifier.SCHEMA_MARKER}\ntheorem obligation_0 : True := trivial\n",
            )
            code, _ = self._run_verify(path)
            self.assertEqual(code, 0)


class WorkflowAxiomGateTests(unittest.TestCase):
    WORKFLOWS = (
        ROOT / ".github" / "workflows" / "lean_build.yml",
        ROOT / ".github" / "workflows" / "release.yml",
    )
    NANODA_WORKFLOWS = (
        ROOT / ".github" / "workflows" / "independent-kernel.yml",
        ROOT / ".github" / "workflows" / "release.yml",
    )

    def test_workflows_run_audit_env_and_wfail(self) -> None:
        for path in self.WORKFLOWS:
            with self.subTest(workflow=path.name):
                text = path.read_text(encoding="utf-8")
                self.assertIn("AuditEnv.lean", text)
                self.assertIn("lake build --wfail", text)
                self.assertNotIn("-KwarningAsError=true", text)
                self.assertNotIn("from verify_emitted_lean import AXIOM_DECL_RE", text)
                self.assertNotIn("AuditAxioms.lean", text)
                self.assertNotIn("lake build Challenge", text)

    def test_nanoda_workflows_enforce_strict_axiom_whitelist(self) -> None:
        for path in self.NANODA_WORKFLOWS:
            with self.subTest(workflow=path.name):
                text = path.read_text(encoding="utf-8")
                self.assertIn('"unsafe_permit_all_axioms": false', text)
                self.assertIn('"unpermitted_axiom_hard_error": true', text)
                self.assertIn(
                    '"permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]',
                    text,
                )
                self.assertNotIn("-KwarningAsError=true", text)


if __name__ == "__main__":
    unittest.main()
