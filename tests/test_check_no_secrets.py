"""Offline tests for `scripts/check_no_secrets.py` secret and layout guards."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import os
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


guard = load_module("check_no_secrets", ROOT / "scripts" / "check_no_secrets.py")


class TempCwd:
    def __enter__(self) -> Path:
        self._td = tempfile.TemporaryDirectory()
        self._old = os.getcwd()
        path = Path(self._td.name)
        os.chdir(path)
        return path

    def __exit__(self, *exc: object) -> None:
        os.chdir(self._old)
        self._td.cleanup()


class SecretPatternTests(unittest.TestCase):
    def test_secret_patterns_are_detected(self) -> None:
        samples = {
            "access.txt": "access_" + "token = 'abc'\n",
            "pending.txt": "pending_" + "secret: xyz\n",
            "bearer.txt": "Authorization: Bea" + "rer abcdefgh12345\n",
            "gh.txt": "token=gh" + "p_" + "a" * 20 + "\n",
            "ghpat.txt": "token=github_" + "pat_" + "a" * 20 + "\n",
            "aws.txt": "AK" + "IA" + "ABCDEFGHIJKLMNOP" + "\n",
            "slack.txt": "xox" + "b-" + "1234567890" + "\n",
            "pem.txt": "-----BEGIN RSA " + "PRIVATE KEY-----\n",
        }
        with TempCwd() as tmp:
            for name, content in samples.items():
                with self.subTest(name=name):
                    (tmp / name).write_text(content, encoding="utf-8")
                    reasons = guard.problems_for(name)
                    self.assertTrue(reasons, msg=f"expected secret hit for {name}")

    def test_clean_file_passes(self) -> None:
        with TempCwd() as tmp:
            (tmp / "clean.txt").write_text("plain documentation text\n", encoding="utf-8")
            self.assertEqual(guard.problems_for("clean.txt"), [])

    def test_binary_file_is_ignored(self) -> None:
        with TempCwd() as tmp:
            (tmp / "blob.bin").write_bytes(b"\x00\x01" + ("access_" + "token").encode() + b"\x00")
            self.assertEqual(guard.problems_for("blob.bin"), [])

    def test_keyword_self_referential_exemption(self) -> None:
        with TempCwd() as tmp:
            keyword_a = "access_" + "token"
            keyword_b = "pending_" + "secret"
            (tmp / "AGENTS.md").write_text(
                f"Never commit {keyword_a} or {keyword_b}.\n", encoding="utf-8"
            )
            self.assertEqual(guard.problems_for("AGENTS.md"), [])
            (tmp / "other.md").write_text(
                f"Never commit {keyword_a}.\n", encoding="utf-8"
            )
            self.assertTrue(guard.problems_for("other.md"))


class LayoutGuardTests(unittest.TestCase):
    def test_root_json_allowlist(self) -> None:
        with TempCwd() as tmp:
            for name in sorted(guard.ALLOWED_ROOT_JSON):
                (tmp / name).write_text("{}\n", encoding="utf-8")
                self.assertEqual(guard.problems_for(name), [], msg=name)
            (tmp / "stray.json").write_text("{}\n", encoding="utf-8")
            reasons = guard.problems_for("stray.json")
            self.assertTrue(any("root-level .json" in reason for reason in reasons))

            nested = tmp / "schemas"
            nested.mkdir()
            (nested / "witness.schema.json").write_text("{}\n", encoding="utf-8")
            self.assertEqual(guard.problems_for("schemas/witness.schema.json"), [])

    def test_forbidden_names_and_prefixes(self) -> None:
        with TempCwd() as tmp:
            for name in ("TODO.md", ".review.json", "HANDOFF-x.md"):
                (tmp / name).write_text("x\n", encoding="utf-8")
                self.assertTrue(guard.problems_for(name), msg=name)
            (tmp / "scratch").mkdir()
            (tmp / "scratch" / "note.txt").write_text("x\n", encoding="utf-8")
            self.assertTrue(guard.problems_for("scratch/note.txt"))

    def test_symlink_rejected(self) -> None:
        with TempCwd() as tmp:
            (tmp / "target.txt").write_text("ok\n", encoding="utf-8")
            link = tmp / "link.txt"
            try:
                link.symlink_to("target.txt")
            except OSError:
                self.skipTest("symlinks unavailable in this environment")
            reasons = guard.problems_for("link.txt")
            self.assertTrue(any("symlink" in reason for reason in reasons))


class MainCliTests(unittest.TestCase):
    def test_paths_mode_clean_and_dirty(self) -> None:
        with TempCwd() as tmp:
            (tmp / "clean.txt").write_text("ok\n", encoding="utf-8")
            (tmp / "dirty.txt").write_text("access_" + "token = 1\n", encoding="utf-8")
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(guard.main(["--paths", "clean.txt"]), 0)
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(guard.main(["--paths", "dirty.txt"]), 1)

    def test_tree_mode_uses_tracked_paths(self) -> None:
        with (
            mock.patch.object(guard, "tracked_paths", return_value=[]),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(guard.main(["--tree"]), 0)
        with (
            mock.patch.object(guard, "staged_paths", return_value=[]),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            self.assertEqual(guard.main(["--staged"]), 0)

    def test_unknown_mode_prints_usage(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(guard.main([]), 2)

    def test_paths_mode_no_args_fails_closed(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(guard.main(["--paths"]), 2)
        self.assertTrue(err.getvalue().strip())

    def test_paths_mode_empty_path_fails_closed(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(guard.main(["--paths", ""]), 2)
        self.assertTrue(err.getvalue().strip())

    def test_paths_mode_nonexistent_file_fails_closed(self) -> None:
        with TempCwd():
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(guard.main(["--paths", "missing.txt"]), 2)
            self.assertIn("missing.txt", err.getvalue())

    def test_paths_mode_directory_fails_closed(self) -> None:
        with TempCwd() as tmp:
            (tmp / "subdir").mkdir()
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(guard.main(["--paths", "subdir"]), 2)
            self.assertIn("subdir", err.getvalue())

    def test_paths_mode_flag_like_token_fails_closed(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(guard.main(["--paths", "--unknown-flag"]), 2)
        self.assertIn("--unknown-flag", err.getvalue())

    def test_paths_mode_mixed_valid_and_nonexistent_fails_closed(self) -> None:
        with TempCwd() as tmp:
            (tmp / "clean.txt").write_text("ok\n", encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(guard.main(["--paths", "clean.txt", "missing.txt"]), 2)
            self.assertIn("missing.txt", err.getvalue())

    def test_paths_mode_valid_clean_files_pass(self) -> None:
        with TempCwd() as tmp:
            (tmp / "a.txt").write_text("alpha\n", encoding="utf-8")
            (tmp / "b.txt").write_text("beta\n", encoding="utf-8")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(guard.main(["--paths", "a.txt", "b.txt"]), 0)
            self.assertIn("2 given file(s) clean", out.getvalue())

    def test_paths_mode_broken_symlink_caught_as_symlink(self) -> None:
        with TempCwd() as tmp:
            link = tmp / "broken.txt"
            try:
                link.symlink_to("does-not-exist.txt")
            except OSError:
                self.skipTest("symlinks unavailable in this environment")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(guard.main(["--paths", "broken.txt"]), 1)
            self.assertIn("symlink", err.getvalue())


if __name__ == "__main__":
    unittest.main()
