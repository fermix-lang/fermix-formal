"""Tests for `scripts/check_formal_rigor.py` and `fmx-tv --emit-abi-v1-header-vectors`."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import check_formal_rigor as rigor


class FormalRigorGateTests(unittest.TestCase):
    def test_repo_passes_formal_rigor_gate(self) -> None:
        errors = rigor.scan_dir(ROOT / "FermixFormal")
        self.assertEqual(errors, [])

    def test_comments_and_strings_do_not_false_positive(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "Clean.lean"
            p.write_text(
                "/- sorry native_decide /- nested admit -/ axiom foo -/\n"
                "-- implemented_by unsafe partial def\n"
                'def msg : String := "sorry native_decide"\n'
                "theorem real_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n",
                encoding="utf-8",
            )
            self.assertEqual(rigor.check_file_banned(p), [])

    def test_detects_banned_bypasses(self) -> None:
        cases = [
            ("sorry", "theorem bad : True := sorry\n"),
            ("native_decide", "theorem bad : 1 + 1 = 2 := by native_decide\n"),
            ("implemented_by", "@[implemented_by foo]\ndef bar : Nat := 0\n"),
            ("custom_axiom", "axiom bogus : False\n"),
            ("partial_def", "partial def loop : Nat := loop\n"),
        ]
        for label, src in cases:
            with self.subTest(label=label), tempfile.TemporaryDirectory() as td:
                p = Path(td) / "Bad.lean"
                p.write_text(src, encoding="utf-8")
                errs = rigor.check_file_banned(p)
                self.assertTrue(any(label in e for e in errs), f"expected {label} in {errs}")

    def test_headline_module_requires_witness_negative_and_non_rfl(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "Headline.lean"
            p.write_text("theorem echo_def (x : Nat) : x = x := rfl\n", encoding="utf-8")
            errs = rigor.check_module_rigor(p)
            self.assertTrue(any("positive satisfiability witness" in e for e in errs), errs)
            self.assertTrue(any("negative counterexample" in e for e in errs), errs)
            self.assertTrue(any("rfl" in e for e in errs), errs)


class AbiV1HeaderVectorsTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "lake not installed in lightweight guards job")
    def test_emit_abi_v1_header_vectors_exact_ssot(self) -> None:
        proc = subprocess.run(
            ["lake", "exe", "fmx-tv", "--emit-abi-v1-header-vectors"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        data = json.loads(proc.stdout)
        self.assertEqual(data["schema"], "fmx-abi-v1-header-vectors-v1")
        self.assertEqual(data["abi_header"]["magic"], 0x464D5831)
        self.assertEqual(data["abi_header"]["major"], 1)
        self.assertEqual(data["abi_header"]["bytes"], 16)
        self.assertEqual(data["abi_header"]["compat_mask"], 0x0000FFFF)
        self.assertEqual(data["abi_header"]["incompat_mask"], 0xFFFF0000)
        self.assertEqual(data["pwt_header"]["bytes"], 64)
        self.assertEqual(data["pwt_header"]["drop_fn_offset"], 64)
        self.assertEqual(data["closure_vtable_option_b"]["drop_offset"], 16)
        self.assertEqual(data["closure_vtable_option_b"]["lp64_call_offset"], 24)
        self.assertEqual(data["closure_vtable_option_b"]["lp64_bytes"], 32)
        self.assertEqual(data["closure_vtable_option_b"]["ilp32_call_offset"], 20)
        self.assertEqual(data["closure_vtable_option_b"]["ilp32_bytes"], 24)
        self.assertEqual(data["generic_buf_handle"]["bytes"], 24)


if __name__ == "__main__":
    unittest.main()
