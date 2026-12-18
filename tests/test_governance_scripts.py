"""Positive and negative unit tests for scripts/verify_ssot.py."""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import verify_ssot as ssot  # noqa: E402  # type: ignore[import-not-found]

VALID_SHA1 = "a" * 40
VALID_SHA256 = "0123456789abcdef" * 4


def _write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def _build_valid_repo(tmp: Path) -> None:
    """Create a minimal synthetic fermix-formal tree that passes all SSOT checks."""
    for rel in ssot.REQUIRED_FILES:
        _write(tmp / rel, f"placeholder for {rel}\n")

    for rel in ssot.CORE_CI_ARTIFACTS:
        if rel.endswith(".yml"):
            _write(
                tmp / rel,
                f"name: CI\njobs:\n  check:\n    steps:\n"
                f"      - uses: actions/checkout@{VALID_SHA1}\n"
                f"      - uses: astral-sh/setup-uv@{VALID_SHA256}\n",
            )
        else:
            _write(tmp / rel, "#!/usr/bin/env python3\n")

    _write(tmp / "lean-toolchain", "leanprover/lean4:v4.29.0\n")
    _write(
        tmp / "FermixFormalCore.lean",
        "import FermixFormal.Basic\n",
    )
    _write(
        tmp / "FermixFormal" / "Basic.lean",
        "public import FermixFormal.Extra\ntheorem sample_thm : True := trivial\n",
    )
    _write(
        tmp / "FermixFormal" / "Extra.lean",
        "theorem helper_thm : True := trivial\n",
    )
    _write(
        tmp / "Challenge.lean",
        "theorem sample_thm : True := by sorry\n",
    )
    _write(
        tmp / "AuditAxioms.lean",
        "import FermixFormal.Basic\n"
        "import FermixFormal.Extra\n"
        "#print axioms FermixFormal.sample_thm\n",
    )
    _write(
        tmp / "SpecCheck.lean",
        "import FermixFormal.Basic\nimport FermixFormal.Extra\n",
    )
    _write(
        tmp / "comparator.json",
        json.dumps({"theorem_names": ["FermixFormal.sample_thm"]}) + "\n",
    )
    _write(
        tmp / "README.md",
        "# fermix-formal\n\n"
        "Built with Lean v4.29.0.\n"
        "Pin 40-char (SHA-1) or 64-char (SHA-256) SHAs.\n"
        "- `FermixFormal/Basic.lean`\n"
        "- `FermixFormal/Extra.lean`\n"
        "- [AGENTS](AGENTS.md)\n"
        "- [External](https://example.com/spec)\n"
        "- [Anchor](#fermix-formal)\n"
        "- External ref: `crates/fermix/src/lib.rs`\n",
    )
    _write(
        tmp / "README.zh-CN.md",
        "# fermix-formal\n\n"
        "使用 Lean v4.29.0 构建。\n"
        "必须锁定 40 位（SHA-1）或 64 位（SHA-256）提交 SHA。\n"
        "- `FermixFormal/Basic.lean`\n"
        "- `FermixFormal/Extra.lean`\n",
    )
    _write(
        tmp / "AGENTS.md",
        "Pin 40-char (SHA-1) or 64-char (SHA-256) SHAs.\n"
        "Run `scripts/verify_ssot.py` before pushing.\n",
    )
    ci_lines = "\n".join(f"  - {rel}" for rel in ssot.CORE_CI_ARTIFACTS)
    _write(
        tmp / "formalization.yaml",
        'toolchain:\n  lean: "v4.29.0"\n'
        "modules:\n"
        "  - FermixFormal/Basic.lean\n"
        "  - FermixFormal/Extra.lean\n"
        "ci_artifacts:\n"
        f"{ci_lines}\n",
    )


class TestVerifySsotGovernance(unittest.TestCase):
    def setUp(self) -> None:
        ssot.failures.clear()

    def tearDown(self) -> None:
        ssot.failures.clear()

    def test_required_files_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_required_files()
                self.assertEqual(ssot.failures, [])

                (tmp / "LICENSE-MULAN").unlink()
                _write(tmp / "TODO.md", "- item\n")
                ssot.check_required_files()
                self.assertTrue(any("LICENSE-MULAN" in msg for msg in ssot.failures))
                self.assertTrue(any("TODO.md" in msg for msg in ssot.failures))

    def test_toolchain_version_and_check_versions_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                version = ssot.toolchain_version()
                self.assertEqual(version, "v4.29.0")
                assert version is not None
                ssot.check_versions(version)
                self.assertEqual(ssot.failures, [])

                _write(tmp / "lean-toolchain", "invalid-toolchain-pin\n")
                self.assertIsNone(ssot.toolchain_version())
                self.assertTrue(any("not a recognised pin" in msg for msg in ssot.failures))

                ssot.failures.clear()
                _write(tmp / "README.md", "No version here\n")
                _write(tmp / "README.zh-CN.md", "没有版本号\n")
                _write(
                    tmp / "formalization.yaml",
                    'lean: "v4.28.0"\nlean: "v4.27.0"\n',
                )
                ssot.check_versions("v4.29.0")
                self.assertTrue(any("README.md" in msg for msg in ssot.failures))
                self.assertTrue(any("README.zh-CN.md" in msg for msg in ssot.failures))
                self.assertTrue(any('lean: "v4.29.0"' in msg for msg in ssot.failures))
                self.assertTrue(any("second Lean version" in msg for msg in ssot.failures))

    def test_check_modules_reachability_and_registration_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_modules()
                self.assertEqual(ssot.failures, [])

                _write(tmp / "FermixFormal" / "Orphan.lean", "def orphan := 1\n")
                ssot.check_modules()
                self.assertTrue(any("not import-reachable" in msg for msg in ssot.failures))
                self.assertTrue(
                    any("not audited in AuditAxioms.lean" in msg for msg in ssot.failures)
                )
                self.assertTrue(any("not locked in SpecCheck.lean" in msg for msg in ssot.failures))
                self.assertTrue(any("not registered in README.md" in msg for msg in ssot.failures))
                self.assertTrue(
                    any("not registered in README.zh-CN.md" in msg for msg in ssot.failures)
                )
                self.assertTrue(
                    any("not listed in formalization.yaml" in msg for msg in ssot.failures)
                )

                ssot.failures.clear()
                for lean_file in (tmp / "FermixFormal").glob("*.lean"):
                    lean_file.unlink()
                ssot.check_modules()
                self.assertTrue(any("no FermixFormal/*.lean" in msg for msg in ssot.failures))

    def test_check_comparator_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_comparator()
                self.assertEqual(ssot.failures, [])

                _write(tmp / "comparator.json", "{not-json")
                ssot.check_comparator()
                self.assertTrue(any("invalid comparator.json" in msg for msg in ssot.failures))

                ssot.failures.clear()
                _write(
                    tmp / "comparator.json",
                    json.dumps({"theorem_names": ["FermixFormal.missing_thm"]}),
                )
                ssot.check_comparator()
                self.assertTrue(any("missing in Challenge.lean" in msg for msg in ssot.failures))
                self.assertTrue(
                    any("missing in FermixFormal/Basic.lean" in msg for msg in ssot.failures)
                )
                self.assertTrue(any("missing `#print axioms`" in msg for msg in ssot.failures))

    def test_check_ci_artifacts_and_sha_pinning_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_ci_artifacts()
                self.assertEqual(ssot.failures, [])

                (tmp / "scripts" / "check_axioms.py").unlink()
                _write(
                    tmp / "formalization.yaml",
                    'lean: "v4.29.0"\nscripts/ghost_script.py\n',
                )
                _write(
                    tmp / ".github" / "workflows" / "guards.yml",
                    "jobs:\n  g:\n    steps:\n      - uses: actions/checkout@v4\n",
                )
                ssot.check_ci_artifacts()
                self.assertTrue(any("missing core CI artifact" in msg for msg in ssot.failures))
                self.assertTrue(
                    any("does not mention core CI artifact" in msg for msg in ssot.failures)
                )
                self.assertTrue(
                    any("references missing workflow/script" in msg for msg in ssot.failures)
                )
                self.assertTrue(any("unpinned GitHub Action" in msg for msg in ssot.failures))

    def test_check_doc_governance_invariants_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            self.assertEqual(ssot.check_doc_governance_invariants(tmp), [])

            _write(tmp / "AGENTS.md", "Always pin a 40-char SHA.\n")
            _write(tmp / "README.zh-CN.md", "请锁定 40 位提交 SHA。\n")
            errors = ssot.check_doc_governance_invariants(tmp)
            self.assertEqual(len(errors), 2)
            self.assertEqual(ssot.failures, [])

            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_doc_governance_invariants(tmp)
                self.assertEqual(len(ssot.failures), 2)

    def test_check_links_positive_and_negative(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            _write(tmp / "docs" / "guide.md", "See [README](../README.md).\n")
            with mock.patch.object(ssot, "ROOT", tmp):
                ssot.check_links()
                self.assertEqual(ssot.failures, [])

                _write(
                    tmp / "docs" / "guide.md",
                    "Broken [link](docs/missing.md) and `scripts/does_not_exist.py`.\n",
                )
                ssot.check_links()
                self.assertTrue(any("broken link" in msg for msg in ssot.failures))
                self.assertTrue(any("broken path" in msg for msg in ssot.failures))

    def test_main_end_to_end_pass_and_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            _build_valid_repo(tmp)
            with mock.patch.object(ssot, "ROOT", tmp):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    rc = ssot.main()
                self.assertEqual(rc, 0)
                self.assertIn("verify_ssot: OK", out.getvalue())

                ssot.failures.clear()
                _write(tmp / "TODO.md", "forbidden\n")
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    rc = ssot.main()
                self.assertEqual(rc, 1)
                self.assertIn("verify_ssot: FAILED", err.getvalue())

    def test_workspace_verify_ssot_passes(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = ssot.main()
        self.assertEqual(rc, 0)
        self.assertEqual(ssot.failures, [])


if __name__ == "__main__":
    unittest.main()
