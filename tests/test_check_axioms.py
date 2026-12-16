"""Offline tests for `scripts/check_axioms.py` with `lake env lean` mocked."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import sys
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


checker = load_module("check_axioms", ROOT / "scripts" / "check_axioms.py")

ALLOWED = "propext,Quot.sound,Classical.choice"


class CheckAxiomsTests(unittest.TestCase):
    def _run(
        self,
        argv: list[str],
        *,
        returncode: int = 0,
        stdout: str = "",
        stderr: str = "",
    ) -> tuple[int, Any]:
        proc = SimpleNamespace(returncode=returncode, stdout=stdout, stderr=stderr)
        with (
            mock.patch.object(sys, "argv", ["check_axioms.py", *argv]),
            mock.patch.object(checker.subprocess, "run", return_value=proc) as run_mock,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            code = int(checker.main())
        return code, run_mock

    def test_allowed_axioms_pass(self) -> None:
        output = (
            "'FermixFormal.MVS.exclusivity_forbids_rw_and_ww_alias' "
            "depends on axioms: [propext, Classical.choice]\n"
            "'FermixFormal.MVS.lifo_drop_sound' does not depend on any axioms\n"
        )
        code, run_mock = self._run(["AuditAxioms.lean", ALLOWED], stdout=output)
        self.assertEqual(code, 0)
        written = run_mock.call_args.args[0]
        self.assertEqual(written[0], "lake")
        self.assertEqual(written[1:3], ["env", "lean"])

    def test_disallowed_axiom_rejected(self) -> None:
        output = (
            "'FermixFormal.Foo.bad' depends on axioms: "
            "[propext, Classical.choice, Lean.ofReduceBool]\n"
        )
        code, _ = self._run(["AuditAxioms.lean", ALLOWED], stdout=output)
        self.assertEqual(code, 1)

    def test_sorry_ax_rejected_even_if_not_parsed(self) -> None:
        code, _ = self._run(
            ["AuditAxioms.lean", ALLOWED],
            stdout="'FermixFormal.Foo.x' does not depend on any axioms\n",
            stderr="warning: declaration uses sorryAx\n",
        )
        self.assertEqual(code, 1)

    def test_zero_parsed_declarations_rejected(self) -> None:
        code, _ = self._run(["AuditAxioms.lean", ALLOWED], stdout="nothing useful\n")
        self.assertEqual(code, 1)

    def test_lean_failure_rejected(self) -> None:
        code, _ = self._run(
            ["AuditAxioms.lean", ALLOWED],
            returncode=1,
            stderr="error: unknown module\n",
        )
        self.assertEqual(code, 1)

    def test_wrong_argument_count_returns_usage_error(self) -> None:
        code, run_mock = self._run(["AuditAxioms.lean"])
        self.assertEqual(code, 2)
        run_mock.assert_not_called()


if __name__ == "__main__":
    unittest.main()
