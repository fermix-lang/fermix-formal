"""Unit tests for scripts/verify_ssot.py SHA-1 and SHA-256 commit pinning."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_ssot as ssot  # type: ignore[import-not-found]


def _make_minimal_repo_for_modules(tmp: Path, audit_env_text: str) -> None:
    (tmp / "FermixFormal").mkdir(parents=True)
    (tmp / "FermixFormal" / "Basic.lean").write_text("", encoding="utf-8")
    (tmp / "FermixFormalCore.lean").write_text(
        "import FermixFormal.Basic\n", encoding="utf-8"
    )
    (tmp / "AuditEnv.lean").write_text(audit_env_text, encoding="utf-8")
    (tmp / "SpecCheck.lean").write_text("FermixFormal.Basic\n", encoding="utf-8")
    (tmp / "README.md").write_text("FermixFormal/Basic.lean\n", encoding="utf-8")
    (tmp / "README.zh-CN.md").write_text("FermixFormal/Basic.lean\n", encoding="utf-8")
    (tmp / "formalization.yaml").write_text("FermixFormal/Basic.lean\n", encoding="utf-8")


class VerifySsotShaPinTests(unittest.TestCase):
    def test_sha_pin_regex_accepts_sha1_and_sha256_and_rejects_invalid(self) -> None:
        sha1 = "a" * 40
        sha256 = "0123456789abcdef" * 4
        self.assertIsNotNone(ssot.SHA_PIN_RE.match(f"actions/checkout@{sha1}"))
        self.assertIsNotNone(ssot.SHA_PIN_RE.match(f"actions/checkout@{sha256}"))

        for bad in (
            "actions/checkout@v7",
            f"actions/checkout@{'a' * 7}",
            f"actions/checkout@{'a' * 39}",
            f"actions/checkout@{'a' * 41}",
            f"actions/checkout@{'a' * 63}",
            f"actions/checkout@{'a' * 65}",
            f"actions/checkout@{'A' * 40}",
            f"actions/checkout@{'A' * 64}",
            f"actions/checkout@{'g' * 40}",
            f"actions/checkout@{'g' * 64}",
            "actions/checkout",
        ):
            self.assertIsNone(ssot.SHA_PIN_RE.match(bad), f"expected rejection for {bad}")

    def test_doc_governance_invariants_rejects_stale_sha40_only(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            (tmp / "AGENTS.md").write_text("Pin a 40-char commit SHA.\n", encoding="utf-8")
            (tmp / "README.zh-CN.md").write_text("锁定 40 位 SHA。\n", encoding="utf-8")
            errors = ssot.check_doc_governance_invariants(tmp)
            self.assertEqual(len(errors), 2)

            (tmp / "AGENTS.md").write_text(
                "Pin a 40-char (SHA-1) or 64-char (SHA-256) commit SHA.\n",
                encoding="utf-8",
            )
            (tmp / "README.zh-CN.md").write_text(
                "锁定 40 位（SHA-1）/ 64 位（SHA-256）SHA。\n",
                encoding="utf-8",
            )
            self.assertEqual(ssot.check_doc_governance_invariants(tmp), [])

    def test_check_modules_rejects_substring_match_for_fermix_formal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _make_minimal_repo_for_modules(
                tmp,
                "import FermixFormalCore\nimport Solution\nimport SpecCheck\n",
            )
            ssot.failures.clear()
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_modules()
            self.assertEqual(
                ssot.failures,
                ["AuditEnv.lean missing `import FermixFormal`"],
            )

    def test_check_modules_rejects_commented_or_prefix_collision_imports(self) -> None:
        cases = (
            (
                "line comment",
                "import FermixFormal\nimport FermixFormalCore\n-- import Solution\nimport SpecCheck\n",
            ),
            (
                "prefix collision",
                "import FermixFormal\nimport FermixFormalCore\nimport SolutionExtra\nimport SpecCheck\n",
            ),
            (
                "block comment",
                "import FermixFormal\nimport FermixFormalCore\n/- import Solution -/\nimport SpecCheck\n",
            ),
            (
                "nested block comment",
                "import FermixFormal\nimport FermixFormalCore\n/- outer /- inner -/ import Solution -/\nimport SpecCheck\n",
            ),
        )
        for label, audit_env_text in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as td:
                tmp = Path(td)
                _make_minimal_repo_for_modules(tmp, audit_env_text)
                ssot.failures.clear()
                with mock.patch.object(ssot, "ROOT", tmp):
                    ssot.check_modules()
                self.assertEqual(
                    ssot.failures,
                    ["AuditEnv.lean missing `import Solution`"],
                )

    def test_check_modules_accepts_exact_imports_with_trailing_comments(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _make_minimal_repo_for_modules(
                tmp,
                (
                    "import FermixFormal -- top-level\n"
                    "import FermixFormalCore\n"
                    "import Solution -- bridge\n"
                    "import SpecCheck\n"
                ),
            )
            ssot.failures.clear()
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_modules()
            self.assertEqual(ssot.failures, [])

    def test_check_ci_artifacts_scans_yaml_workflows(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            wf_dir = tmp / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (tmp / "scripts").mkdir(parents=True)
            for rel in ssot.CORE_CI_ARTIFACTS:
                path = tmp / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("", encoding="utf-8")
            (tmp / "formalization.yaml").write_text(
                "\n".join(ssot.CORE_CI_ARTIFACTS) + "\n",
                encoding="utf-8",
            )
            (wf_dir / "extra.yaml").write_text(
                "jobs:\n  lint:\n    steps:\n      - uses: actions/checkout@v4\n",
                encoding="utf-8",
            )
            ssot.failures.clear()
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_ci_artifacts()
            self.assertEqual(len(ssot.failures), 1)
            self.assertIn(".github/workflows/extra.yaml:4:", ssot.failures[0])
            self.assertIn("actions/checkout@v4", ssot.failures[0])

    def test_verify_ssot_passes_on_workspace(self) -> None:
        ssot.failures.clear()
        self.assertEqual(ssot.main(), 0)
        self.assertEqual(ssot.failures, [])


if __name__ == "__main__":
    unittest.main()
