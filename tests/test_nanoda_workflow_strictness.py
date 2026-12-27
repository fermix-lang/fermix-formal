"""Contract tests for TCB hardening, nanoda explicit roots, rigor tombstone, and CODEOWNERS."""

from __future__ import annotations

import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

NANODA_WORKFLOWS = (
    ROOT / ".github" / "workflows" / "independent-kernel.yml",
    ROOT / ".github" / "workflows" / "release.yml",
)

EXPECTED_PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
EXPECTED_EXPORT_CMD = (
    'lake env "$LEAN4EXPORT_BIN" FermixFormal FermixFormalCore Solution SpecCheck '
    '-- "${decls[@]}" > "$RUNNER_TEMP/core.export"'
)


def _extract_nanoda_json_blocks(workflow_text: str) -> list[dict[str, object]]:
    pattern = re.compile(
        r'cat\s*>\s*"\$RUNNER_TEMP/nanoda-core\.json"\s*<<JSON\n(.*?)\n\s*JSON',
        re.DOTALL,
    )
    blocks: list[dict[str, object]] = []
    for match in pattern.finditer(workflow_text):
        blocks.append(json.loads(match.group(1)))
    return blocks


class NanodaAndTcbHardeningTests(unittest.TestCase):
    def test_nanoda_workflows_export_all_four_audited_roots(self) -> None:
        for wf in NANODA_WORKFLOWS:
            with self.subTest(workflow=wf.name):
                text = wf.read_text(encoding="utf-8")
                self.assertIn("scripts/list_audited_decls.lean", text)
                self.assertIn('mapfile -t decls < "$RUNNER_TEMP/core-decls.txt"', text)
                self.assertIn(EXPECTED_EXPORT_CMD, text)
                self.assertIn("sorryAx", text)
                blocks = _extract_nanoda_json_blocks(text)
                self.assertEqual(len(blocks), 1, f"expected 1 nanoda-core.json block in {wf.name}")
                cfg = blocks[0]
                self.assertEqual(cfg["permitted_axioms"], EXPECTED_PERMITTED_AXIOMS)
                self.assertNotIn("sorryAx", cfg["permitted_axioms"])
                self.assertIs(cfg["unsafe_permit_all_axioms"], False)
                self.assertIs(cfg["unpermitted_axiom_hard_error"], True)

    def test_audit_env_and_root_lister_cover_fermix_formal_and_lock_repr_type(self) -> None:
        audit_text = (ROOT / "AuditEnv.lean").read_text(encoding="utf-8")
        lister_text = (ROOT / "scripts" / "list_audited_decls.lean").read_text(encoding="utf-8")
        for label, text in (("AuditEnv.lean", audit_text), ("list_audited_decls.lean", lister_text)):
            with self.subTest(file=label):
                for mod in ("FermixFormal", "FermixFormalCore", "Solution", "SpecCheck"):
                    self.assertIn(f"import {mod}", text)
                self.assertIn('s == "FermixFormal"', text)
                self.assertIn('s == "FermixFormalCore"', text)
                self.assertIn('s.startsWith "FermixFormal."', text)
                self.assertIn('s == "Solution"', text)
                self.assertIn('s == "SpecCheck"', text)
        self.assertIn("codomainHeadName", audit_text)
        self.assertIn("Std.Format", audit_text)
        self.assertIn("isAutoReprOpaque env n", audit_text)
        self.assertIn("isAutoReprOpaque env n.getPrefix", audit_text)
        self.assertIn("throwError", lister_text)

    def test_check_formal_rigor_tombstoned_everywhere(self) -> None:
        self.assertFalse(
            (ROOT / "scripts" / "check_formal_rigor.py").exists(),
            "scripts/check_formal_rigor.py must stay tombstoned",
        )
        for wf in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
            with self.subTest(workflow=wf.name):
                self.assertNotIn("check_formal_rigor.py", wf.read_text(encoding="utf-8"))

    def test_codeowners_locks_tcb_surface(self) -> None:
        codeowners = ROOT / ".github" / "CODEOWNERS"
        self.assertTrue(codeowners.is_file(), ".github/CODEOWNERS must exist")
        text = codeowners.read_text(encoding="utf-8")
        for protected in (
            "/AuditEnv.lean",
            "/SpecCheck.lean",
            "/FermixFormal.lean",
            "/FermixFormalCore.lean",
            "/lakefile.lean",
            "/specs/",
            "/.github/workflows/",
            "/.github/CODEOWNERS",
        ):
            with self.subTest(path=protected):
                self.assertRegex(text, rf"(?m)^{re.escape(protected)}\s+@3y3y3y-huaiji\b")


if __name__ == "__main__":
    unittest.main()
