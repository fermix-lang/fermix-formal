"""Unit tests for scripts/verify_ssot.py SHA-1 and SHA-256 commit pinning."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_ssot as ssot  # type: ignore[import-not-found]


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

    def test_verify_ssot_passes_on_workspace(self) -> None:
        ssot.failures.clear()
        self.assertEqual(ssot.main(), 0)
        self.assertEqual(ssot.failures, [])


if __name__ == "__main__":
    unittest.main()
