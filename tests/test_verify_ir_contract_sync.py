"""Contract tests for scripts/verify_ir_contract_sync.py anti-drift gate."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_ir_contract_sync as sync_gate


class TestVerifyIrContractSync(unittest.TestCase):
    def setUp(self) -> None:
        self.snapshot = json.loads(
            (REPO_ROOT / "scripts" / "ir_contract_snapshot.json").read_text(encoding="utf-8")
        )

    def test_current_formal_tree_passes_sync_gate(self) -> None:
        errors = sync_gate.check_lean_against_snapshot(REPO_ROOT, self.snapshot)
        self.assertEqual(errors, [], f"Unexpected IR contract drift: {errors}")

    def test_detects_prim_code_swap_and_phantom_variant(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ff = root / "FermixFormal"
            ff.mkdir(parents=True)
            # Reproduces the exact #190 drift: 10=usize, 11=isize, 14=char, 15=str
            (ff / "AbiClassifier.lean").write_text(
                "inductive CanonicalPrimTag where\n"
                "  | void | bool | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64\n"
                "  | usize | isize | f32 | f64 | char | str | cstr\n"
                "def toCode : CanonicalPrimTag -> Int\n"
                "  | .void => 0 | .bool => 1 | .i8 => 2 | .i16 => 3 | .i32 => 4 | .i64 => 5\n"
                "  | .u8 => 6 | .u16 => 7 | .u32 => 8 | .u64 => 9 | .usize => 10 | .isize => 11\n"
                "  | .f32 => 12 | .f64 => 13 | .char => 14 | .str => 15 | .cstr => 16\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_lean_against_snapshot(root, self.snapshot)
            self.assertEqual(len(errors), 1)
            self.assertIn("AbiClassifier.lean CanonicalPrimTag.toCode drifted", errors[0])

    def test_detects_fc2_view_field_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ff = root / "FermixFormal"
            ff.mkdir(parents=True)
            # Reproduces the #189 abstract-field drift (sizeBytes instead of id/count_or_lanes/layout)
            (ff / "CoreIrLowering.lean").write_text(
                "structure Fc2TypeView where\n"
                "  valid : Bool\n"
                "  kindTag : Int\n"
                "  elemTypeIdx : Int\n"
                "  sizeBytes : Nat\n"
                "  flags : Nat\n"
                "  deriving Repr, DecidableEq\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_lean_against_snapshot(root, self.snapshot)
            self.assertEqual(len(errors), 1)
            self.assertIn("CoreIrLowering.lean Fc2TypeView fields drifted", errors[0])

    def test_detects_hir_view_and_cfg_term_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ff = root / "FermixFormal"
            ff.mkdir(parents=True)
            # Reproduces the #191 5-terminator drift
            (ff / "VerifiedLowering.lean").write_text(
                "structure HirStmtView where\n"
                "  valid : Bool\n"
                "  kindTag : Nat\n"
                "  bbId : Int\n"
                "  deriving Repr, DecidableEq\n"
                "def classifyHirTermTag : Nat -> HirTermKind\n"
                "  | 1 => .termGoto\n"
                "  | 2 => .termBranch\n"
                "  | 3 => .termReturn\n"
                "  | _ => .nonTerm\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_lean_against_snapshot(root, self.snapshot)
            self.assertEqual(len(errors), 2)
            self.assertTrue(any("HirStmtView fields drifted" in e for e in errors))
            self.assertTrue(any("classifyHirTermTag drifted" in e for e in errors))

    def test_detects_stage1_fmx_source_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            froot = Path(tmp)
            src = froot / "bootstrap" / "stage1" / "src"
            src.mkdir(parents=True)
            (src / "fcore_v2.fmx").write_text(
                "const FC2_PRIM_VOID: i64 = 0;\n"
                "pub struct Fc2TypeView { pub valid: bool, }\n",
                encoding="utf-8",
            )
            (src / "hir_cfg.fmx").write_text(
                "const HIR_STMT_DECL: i64 = 1;\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_stage1_against_snapshot(froot, self.snapshot)
            self.assertGreaterEqual(len(errors), 2)
            self.assertTrue(any("Stage-1 FC2_PRIM constants drifted" in e for e in errors))
            self.assertTrue(any("Stage-1 view struct Fc2TypeView fields drifted" in e for e in errors))


if __name__ == "__main__":
    unittest.main()
