"""Offline tests for `tools/audit_inventory.py` inventory and CI coverage audits."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


auditor = load_module("audit_inventory", ROOT / "tools" / "audit_inventory.py")


class InventoryCountTests(unittest.TestCase):
    def test_workspace_inventory_matches_canonical_counts(self) -> None:
        inv = auditor.count_inventory(ROOT)
        self.assertEqual(inv["modules"], 46)
        self.assertEqual(inv["theorems"], 1245)
        self.assertEqual(inv["public_theorems"], 1097)
        self.assertEqual(inv["defs"], 1019)
        self.assertEqual(inv["print_axioms"], 1067)

    def test_strip_lean_comments_handles_nested_blocks_and_strings(self) -> None:
        src = (
            "theorem a : True := trivial -- theorem fake\n"
            "/- outer /- inner theorem fake -/ still comment theorem fake -/\n"
            'def s := "theorem fake"\n'
            "theorem b : True := trivial\n"
        )
        stripped = auditor.strip_lean_comments(src)
        self.assertEqual(stripped.count("theorem"), 2)
        self.assertIn("theorem a", stripped)
        self.assertIn("theorem b", stripped)


class DocsConsistencyTests(unittest.TestCase):
    def test_workspace_docs_pass(self) -> None:
        self.assertEqual(auditor.check_docs(ROOT), [])

    def test_stale_counts_are_reported(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "FermixFormal", tmp / "FermixFormal")
            shutil.copy2(ROOT / "AuditAxioms.lean", tmp / "AuditAxioms.lean")
            shutil.copy2(ROOT / "README.md", tmp / "README.md")
            shutil.copy2(ROOT / "README.zh-CN.md", tmp / "README.zh-CN.md")
            shutil.copy2(ROOT / "formalization.yaml", tmp / "formalization.yaml")
            (tmp / "docs").mkdir()
            shutil.copy2(ROOT / "docs" / "ROADMAP.md", tmp / "docs" / "ROADMAP.md")
            shutil.copy2(
                ROOT / "docs" / "ROADMAP.zh-CN.md", tmp / "docs" / "ROADMAP.zh-CN.md"
            )

            readme = (tmp / "README.md").read_text(encoding="utf-8")
            readme = readme.replace("46 modules", "38 modules").replace(
                "1245 theorems", "850 theorems"
            )
            (tmp / "README.md").write_text(readme, encoding="utf-8")

            yaml_text = (tmp / "formalization.yaml").read_text(encoding="utf-8")
            yaml_text = yaml_text.replace(
                '    - "FermixFormal/FCoreV2C23Bridge.lean"\n', ""
            )
            (tmp / "formalization.yaml").write_text(yaml_text, encoding="utf-8")

            errors = auditor.check_docs(tmp)
            joined = "\n".join(errors)
            self.assertIn("README.md: missing canonical modules count", joined)
            self.assertIn("README.md: retains stale modules count", joined)
            self.assertIn("README.md: retains stale theorems count", joined)
            self.assertIn("formalization.yaml: modules list missing", joined)
            self.assertNotIn("README.zh-CN.md: retains stale", joined)

    def test_missing_docs_are_reported(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "FermixFormal", tmp / "FermixFormal")
            shutil.copy2(ROOT / "AuditAxioms.lean", tmp / "AuditAxioms.lean")
            errors = auditor.check_docs(tmp)
            joined = "\n".join(errors)
            self.assertIn("missing required documentation file: README.md", joined)
            self.assertIn("missing required documentation file: formalization.yaml", joined)
            self.assertIn("missing required documentation file: docs/ROADMAP.md", joined)
            self.assertIn(
                "missing required documentation file: docs/ROADMAP.zh-CN.md", joined
            )


class CiCoverageTests(unittest.TestCase):
    def test_workspace_auto_discovery_covers_all_modules(self) -> None:
        workflow = ROOT / ".github" / "workflows" / "lean_build.yml"
        before = workflow.read_text(encoding="utf-8")
        report = auditor.report_ci_coverage(ROOT)
        after = workflow.read_text(encoding="utf-8")
        self.assertEqual(before, after, "report_ci_coverage must be read-only")
        self.assertTrue(report["workflow_exists"])
        self.assertEqual(len(report["checked"]), 46)
        self.assertEqual(report["missing"], [])

    def test_hardcoded_loop_reports_omitted_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            (tmp / "FermixFormal").mkdir()
            (tmp / "FermixFormal" / "Alpha.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (tmp / "FermixFormal" / "Beta.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            wf_dir = tmp / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "lean_build.yml").write_text(
                "steps:\n"
                "  - name: Kernel replay (leanchecker)\n"
                "    run: |\n"
                "      for m in \\\n"
                "        FermixFormal.Alpha; do\n"
                "        lake env leanchecker \"$m\"\n"
                "      done\n",
                encoding="utf-8",
            )
            report = auditor.report_ci_coverage(tmp)
            self.assertEqual(report["checked"], ["Alpha"])
            self.assertEqual(report["missing"], ["Beta"])

    def test_complete_workflow_has_no_missing_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            (tmp / "FermixFormal").mkdir()
            (tmp / "FermixFormal" / "Alpha.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (tmp / "FermixFormal" / "Beta.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            wf_dir = tmp / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "lean_build.yml").write_text(
                "steps:\n"
                "  - name: Kernel replay (leanchecker)\n"
                "    run: |\n"
                "      for m in \\\n"
                "        FermixFormal.Alpha \\\n"
                "        FermixFormal.Beta; do\n"
                "        lake env leanchecker \"$m\"\n"
                "      done\n",
                encoding="utf-8",
            )
            report = auditor.report_ci_coverage(tmp)
            self.assertEqual(report["checked"], ["Alpha", "Beta"])
            self.assertEqual(report["missing"], [])


class CliTests(unittest.TestCase):
    def test_cli_modes_and_usage(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(auditor.main(["--check-docs"]), 0)
        self.assertIn("--check-docs: OK", out.getvalue())

        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(auditor.main(["--report-ci-coverage"]), 0)
        self.assertIn("Missing from leanchecker loop (0): none", out.getvalue())

        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(auditor.main([]), 2)


if __name__ == "__main__":
    unittest.main()
