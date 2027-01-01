"""Unit tests for scripts/verify_ir_contract_sync.py (mechanical IR anti-drift gate)."""

from __future__ import annotations

import copy
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_ir_contract_sync as sync_gate

_SNAPSHOT = json.loads(
    (REPO_ROOT / "scripts" / "ir_contract_snapshot.json").read_text(encoding="utf-8")
)


def _clone_formal_modules(dst: Path) -> None:
    ff_dst = dst / "FermixFormal"
    ff_dst.mkdir(parents=True, exist_ok=True)
    for mod in ("AbiClassifier.lean", "CoreIrLowering.lean", "VerifiedLowering.lean"):
        shutil.copy2(REPO_ROOT / "FermixFormal" / mod, ff_dst / mod)


class TestVerifyIrContractSync(unittest.TestCase):
    def test_current_formal_tree_passes_sync_gate(self) -> None:
        errors = sync_gate.check_lean_against_snapshot(REPO_ROOT, _SNAPSHOT)
        self.assertEqual(errors, [])

    def test_detects_prim_code_swap_and_phantom_variant(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            _clone_formal_modules(root)
            abi = root / "FermixFormal" / "AbiClassifier.lean"
            abi.write_text(
                "inductive CanonicalPrimTag where | void | char\n"
                "def CanonicalPrimTag.toCode : CanonicalPrimTag -> Int\n"
                "  | .void => 0\n"
                "  | .char => 10\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_lean_against_snapshot(root, _SNAPSHOT)
            self.assertTrue(any("CanonicalPrimTag.toCode drifted" in e for e in errors))

    def test_detects_fc2_view_field_and_oob_sentinel_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            _clone_formal_modules(root)
            cil = root / "FermixFormal" / "CoreIrLowering.lean"
            text = cil.read_text(encoding="utf-8")
            drifted = text.replace("count_or_lanes : Int", "lanes : Int").replace(
                "param_start := -1", "param_start := 0"
            )
            cil.write_text(drifted, encoding="utf-8")
            errors = sync_gate.check_lean_against_snapshot(root, _SNAPSHOT)
            self.assertTrue(any("Fc2TypeView fields drifted" in e for e in errors))
            self.assertTrue(any("invalidFnView OOB sentinel drifted" in e for e in errors))

    def test_detects_hir_view_oob_and_tag_classifier_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            _clone_formal_modules(root)
            vl = root / "FermixFormal" / "VerifiedLowering.lean"
            text = vl.read_text(encoding="utf-8")
            drifted = (
                text.replace("| 4 => .bufFill", "| 4 => .bufWrite")
                .replace("| 7 => .unreachable", "| 7 => .jump")
                .replace("c := 0 }", "c := -1 }")
            )
            vl.write_text(drifted, encoding="utf-8")
            errors = sync_gate.check_lean_against_snapshot(root, _SNAPSHOT)
            self.assertTrue(any("classifyHirStmtTag drifted" in e for e in errors))
            self.assertTrue(any("classifyCfgTermTag drifted" in e for e in errors))
            self.assertTrue(any("projectHirEdgeView OOB sentinel drifted" in e for e in errors))

    def test_rejects_deleted_required_view_struct(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            _clone_formal_modules(root)
            (root / "FermixFormal" / "CoreIrLowering.lean").write_text(
                "-- empty module\n", encoding="utf-8"
            )
            errors = sync_gate.check_lean_against_snapshot(root, _SNAPSHOT)
            self.assertTrue(any("missing required view structure Fc2TypeView" in e for e in errors))
            self.assertTrue(
                any("missing required OOB sentinel def invalidFnView" in e for e in errors)
            )

    def test_detects_stage1_fmx_source_abi_and_oob_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            froot = Path(tmpdir)
            src = froot / "bootstrap" / "stage1" / "src"
            src.mkdir(parents=True)
            (src / "fcore_v2.fmx").write_text(
                "const FC2_PRIM_VOID: i64 = 0;\n"
                "pub struct Fc2TypeView { pub valid: bool, }\n"
                "fn fc2_type_view() -> Fc2TypeView {\n"
                "    return Fc2TypeView.{ valid: false, id: type_id_none(), flags: 99 };\n"
                "}\n",
                encoding="utf-8",
            )
            (src / "hir_cfg.fmx").write_text(
                "const HIR_STMT_DECL: i64 = 1;\n",
                encoding="utf-8",
            )
            (src / "abi_ir.fmx").write_text(
                "const ABI_PRIM_VOID: i64 = 99;\n"
                "pub struct AbiDeclView { pub valid: bool, }\n"
                "fn abi_decl_view() -> AbiDeclView {\n"
                "    return AbiDeclView.{ valid: false, idx: 0 };\n"
                "}\n",
                encoding="utf-8",
            )
            errors = sync_gate.check_stage1_against_snapshot(froot, _SNAPSHOT)
            self.assertTrue(any("Stage-1 FC2_PRIM constants drifted" in e for e in errors))
            self.assertTrue(any("Stage-1 ABI_PRIM constants drifted" in e for e in errors))
            self.assertTrue(any("Stage-1 ABI_PRIM diverged from FC2_PRIM" in e for e in errors))
            self.assertTrue(any("Stage-1 view struct Fc2TypeView" in e and "fields drifted" in e for e in errors))
            self.assertTrue(any("Stage-1 view struct AbiDeclView" in e and "lean-proved" in e for e in errors))
            self.assertTrue(any("Stage-1 Fc2TypeView OOB sentinel drifted" in e for e in errors))
            self.assertTrue(any("Stage-1 AbiDeclView OOB sentinel drifted" in e for e in errors))

    def test_detects_abi_view_field_and_oob_sentinel_drift(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            root = Path(tmpdir)
            _clone_formal_modules(root)
            abi = root / "FermixFormal" / "AbiClassifier.lean"
            text = abi.read_text(encoding="utf-8")
            drifted = text.replace("first_variant : Int", "first_var : Int").replace(
                "ret_err_pos := -1", "ret_err_pos := 0"
            )
            abi.write_text(drifted, encoding="utf-8")
            errors = sync_gate.check_lean_against_snapshot(root, _SNAPSHOT)
            self.assertTrue(any("AbiEnumView fields drifted" in e for e in errors))
            self.assertTrue(any("abiFnViewOob OOB sentinel drifted" in e for e in errors))

    def test_tiered_schema_structure_and_fc2_fn_header_removed(self) -> None:
        self.assertEqual(sync_gate.validate_snapshot_schema(_SNAPSHOT), [])
        self.assertEqual(_SNAPSHOT["schema_version"], 4)
        self.assertNotIn("views", _SNAPSHOT)
        self.assertEqual(
            set(_SNAPSHOT["lean_proved_views"].keys()),
            {
                "Fc2TypeView",
                "Fc2FnView",
                "Fc2ExprView",
                "HirStmtView",
                "HirBbSealView",
                "HirEdgeView",
                "AbiDeclView",
                "AbiFnView",
                "AbiParamView",
                "AbiStructView",
                "AbiEnumView",
            },
        )
        self.assertEqual(
            set(_SNAPSHOT["stage1_structural_views"].keys()),
            {
                "Fc2FnParamView",
                "Fc2LayoutView",
                "HirSymView",
            },
        )
        for vname, meta in _SNAPSHOT["stage1_structural_views"].items():
            self.assertIs(meta.get("lean_verified"), False, msg=f"{vname} must have lean_verified=false")
        self.assertNotIn("Fc2FnHeaderView", _SNAPSHOT["lean_proved_views"])
        self.assertNotIn("Fc2FnHeaderView", _SNAPSHOT["stage1_structural_views"])
        self.assertNotIn("Fc2FnHeaderView", _SNAPSHOT["oob_sentinels"])
        self.assertEqual(len(_SNAPSHOT["oob_sentinels"]), 14)

    def test_rejects_unproved_view_in_lean_proved_views(self) -> None:
        bad = copy.deepcopy(_SNAPSHOT)
        bad["lean_proved_views"]["Fc2FnParamView"] = bad["stage1_structural_views"].pop("Fc2FnParamView")["fields"]
        errors = sync_gate.check_lean_against_snapshot(REPO_ROOT, bad)
        self.assertTrue(any("without Lean 4 checks" in e and "Fc2FnParamView" in e for e in errors))

    def test_rejects_stage1_view_claiming_lean_verified_true(self) -> None:
        bad = copy.deepcopy(_SNAPSHOT)
        bad["stage1_structural_views"]["HirSymView"]["lean_verified"] = True
        errors = sync_gate.check_lean_against_snapshot(REPO_ROOT, bad)
        self.assertTrue(any("must explicitly set 'lean_verified': false" in e for e in errors))

    def test_rejects_legacy_flat_views_key(self) -> None:
        bad = copy.deepcopy(_SNAPSHOT)
        bad["views"] = {"Fc2TypeView": ["valid"]}
        errors = sync_gate.validate_snapshot_schema(bad)
        self.assertTrue(any("legacy flat 'views' map is forbidden" in e for e in errors))

    def test_rejects_oob_sentinel_mismatch_and_tier_overlap(self) -> None:
        bad_oob = copy.deepcopy(_SNAPSHOT)
        bad_oob["oob_sentinels"]["Fc2FnHeaderView"] = {"valid": False}
        errors_oob = sync_gate.validate_snapshot_schema(bad_oob)
        self.assertTrue(any("not in tiered schema" in e and "Fc2FnHeaderView" in e for e in errors_oob))

        bad_overlap = copy.deepcopy(_SNAPSHOT)
        bad_overlap["stage1_structural_views"]["Fc2TypeView"] = {
            "lean_verified": False,
            "fields": bad_overlap["lean_proved_views"]["Fc2TypeView"],
        }
        errors_overlap = sync_gate.validate_snapshot_schema(bad_overlap)
        self.assertTrue(any("both lean_proved_views and stage1_structural_views" in e for e in errors_overlap))


if __name__ == "__main__":
    unittest.main()
