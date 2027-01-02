"""Contract tests for the shared Trae hook guard engine and repo policy JSON."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import trae_hook_guard as guard

BJ = timezone(timedelta(hours=8))


class TraeHookContractTests(unittest.TestCase):
    def test_hooks_config_registers_all_events(self) -> None:
        cfg = json.loads((ROOT / ".trae" / "hooks.json").read_text(encoding="utf-8"))
        self.assertEqual(cfg.get("version"), 1)
        hooks = cfg.get("hooks", {})
        for event in ("SessionStart", "PreToolUse", "Stop"):
            self.assertIn(event, hooks)
            self.assertTrue(hooks[event])
        self.assertGreater(hooks["Stop"][0]["loop_limit"], 0)

    def test_policy_loads_with_expected_repo_contract(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        self.assertEqual(policy.repo, "fermix-lang/fermix-formal")
        self.assertEqual(policy.in_progress_label, "status:in-progress")
        self.assertEqual(policy.protected_branches, frozenset({"main", "master"}))
        self.assertEqual(
            tuple(g.label for g in policy.local_gate_commands),
            (
                "check_no_secrets",
                "verify_ssot",
                "guard-unittest",
            ),
        )

    def test_session_start_injects_repo_context(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        out = guard.handle_session_start(policy=policy)
        hso = out["hookSpecificOutput"]
        self.assertEqual(hso["hookEventName"], "SessionStart")
        self.assertEqual(hso["additionalContext"], policy.session_start_context)
        self.assertIn("agent:ready", hso["additionalContext"])

    def test_pre_tool_use_blocks_dangerous_commands(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        dangerous = (
            "rm -rf /",
            "rm -rf ~",
            "git push --force origin feat/demo",
            "git push origin main",
            "git push origin HEAD:master",
            "git reset --hard HEAD~1",
            "gh pr merge 1 --squash",
        )
        for cmd in dangerous:
            with self.subTest(cmd=cmd):
                res = guard.handle_pre_tool_use(
                    {"tool_name": "Bash", "tool_input": {"command": cmd}},
                    repo_root=ROOT,
                    policy=policy,
                )
                self.assertEqual(res["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_pre_tool_use_allows_safe_commands(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        for cmd in ("git status -s", "git push origin feat/demo", "gh pr view 1"):
            with self.subTest(cmd=cmd):
                self.assertEqual(
                    guard.handle_pre_tool_use(
                        {"tool_name": "Bash", "tool_input": {"command": cmd}},
                        repo_root=ROOT,
                        policy=policy,
                    ),
                    {},
                )

    def test_pre_tool_use_protects_policy_paths_and_allows_normal_paths(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        protected = (
            "TODO.md",
            "todo.md",
            "lakefile.lean",
            "lakefile.toml",
            "lean-toolchain",
            ".trae/hooks.json",
            ".github/workflows/lean_build.yml",
            "scripts/verify_ssot.py",
            "scripts/trae_hook_guard.py",
            "scripts/trae_hook_policy.json",
        )
        for rel in protected:
            with self.subTest(protected=rel):
                res = guard.handle_pre_tool_use(
                    {"tool_name": "Write", "tool_input": {"file_path": rel}},
                    repo_root=ROOT,
                    policy=policy,
                )
                self.assertEqual(res["hookSpecificOutput"]["permissionDecision"], "deny")

        allowed = (
            "FermixFormal/MVS.lean",
            "docs/ROADMAP.md",
        )
        for rel in allowed:
            with self.subTest(allowed=rel):
                self.assertEqual(
                    guard.handle_pre_tool_use(
                        {"tool_name": "Write", "tool_input": {"file_path": rel}},
                        repo_root=ROOT,
                        policy=policy,
                    ),
                    {},
                )

        self.assertEqual(
            guard.handle_pre_tool_use(
                {"tool_name": "Read", "tool_input": {"file_path": "scripts/verify_ssot.py"}},
                repo_root=ROOT,
                policy=policy,
            ),
            {},
        )

    def test_stop_hook_respects_peak_and_off_peak_windows(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        peak = datetime(2026, 12, 21, 10, 0, tzinfo=BJ)
        self.assertEqual(guard.handle_stop(ROOT, now=peak, policy=policy), {})

        off_peak = datetime(2026, 12, 20, 21, 0, tzinfo=BJ)
        blocked = guard.handle_stop(
            ROOT,
            now=off_peak,
            policy=policy,
            git_checker=lambda _r: ["dirty"],
            github_checker=lambda _r: [],
            local_gate_runner=lambda _r: [],
            ci_checker=lambda _r, _b: [],
        )
        self.assertEqual(blocked.get("decision"), "block")

    def test_local_gate_sets_skip_env_and_honors_skip_flag(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        seen_envs: list[dict[str, str] | None] = []

        def fake_run(
            cmd: list[str],
            cwd: Path,
            timeout: int = 60,
            *,
            env: dict[str, str] | None = None,
        ) -> subprocess.CompletedProcess[str]:
            del cwd, timeout
            seen_envs.append(env)
            return subprocess.CompletedProcess(cmd, 0, "", "")

        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("TRAE_HOOK_SKIP_LOCAL_GATE", None)
            with mock.patch.object(guard, "_run_cmd", side_effect=fake_run):
                self.assertEqual(guard.run_local_gate(ROOT, policy=policy), [])
        self.assertEqual(len(seen_envs), len(policy.local_gate_commands))
        for env in seen_envs:
            self.assertIsNotNone(env)
            assert env is not None
            self.assertEqual(env.get("TRAE_HOOK_SKIP_LOCAL_GATE"), "1")

        with mock.patch.dict(os.environ, {"TRAE_HOOK_SKIP_LOCAL_GATE": "1"}, clear=False):
            self.assertEqual(guard.run_local_gate(ROOT, policy=policy), [])

    def test_d4_path_traversal_and_repo_root_escape(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        blocked_paths = (
            "a/../lakefile.lean",
            "a/../scripts/trae_hook_guard.py",
            "a/../.trae/hooks.json",
            "a/../TODO.md",
            "a/../todo.md",
            "a/b/../../TODO.md",
            "./a/../lakefile.lean",
            r"a\..\lakefile.lean",
            "..",
            "../secret.txt",
            "a/../../outside.lean",
            r"a\..\..\outside.lean",
        )
        for raw_path in blocked_paths:
            with self.subTest(blocked_path=raw_path):
                res = guard.handle_pre_tool_use(
                    {"tool_name": "Write", "tool_input": {"file_path": raw_path}},
                    repo_root=ROOT,
                    policy=policy,
                )
                self.assertEqual(res["hookSpecificOutput"]["permissionDecision"], "deny")

        allowed_paths = (
            "src/foo.lean",
            "docs/a/../notes.md",
            "./docs/a/../notes.md",
        )
        for raw_path in allowed_paths:
            with self.subTest(allowed_path=raw_path):
                self.assertEqual(
                    guard.handle_pre_tool_use(
                        {"tool_name": "Write", "tool_input": {"file_path": raw_path}},
                        repo_root=ROOT,
                        policy=policy,
                    ),
                    {},
                )

    def test_d5_env_wrapper_and_force_push_bypasses(self) -> None:
        policy = guard.load_policy(repo_root=ROOT)
        blocked_commands = (
            "env git push --force origin feat",
            "/usr/bin/env FOO=bar git push --force origin feat",
            "env -i git push --force origin feat",
            "env -0 git push origin main",
            "env --ignore-environment git push origin main",
            "env -u FOO git push -f origin feat",
            "env --unset=FOO git push -f origin feat",
            "env -C /tmp git push -f origin feat",
            "env --chdir=/tmp git push -f origin feat",
            "env -S 'git push --force origin feat'",
            "env -- git push --force origin feat",
            "env FOO=1 env -i -- git reset --hard HEAD",
            "git push -uf origin feat",
            "git push -fu origin feat",
            "git push -nf origin feat",
            "git push --force-if-includes origin feat",
            "git push origin +feat",
            "git push origin +src:dst",
            "git push -- origin +main",
            "git push -- origin +feat",
            "git push -o +foo origin main",
        )
        for cmd in blocked_commands:
            with self.subTest(blocked_cmd=cmd):
                res = guard.handle_pre_tool_use(
                    {"tool_name": "Bash", "tool_input": {"command": cmd}},
                    repo_root=ROOT,
                    policy=policy,
                )
                self.assertEqual(res["hookSpecificOutput"]["permissionDecision"], "deny")

        allowed_commands = (
            "git push origin feat",
            "git push -u origin feat",
            "git push origin feat+1",
            "git push -o +foo origin feat",
            "git push -o -f origin feat",
            "git push -c core.editor=true origin feat",
            "git push --push-option +foo origin feat",
            'git commit -m "a+b"',
            "env FOO=bar git status",
            "env -i -- git status -s",
        )
        for cmd in allowed_commands:
            with self.subTest(allowed_cmd=cmd):
                self.assertEqual(
                    guard.handle_pre_tool_use(
                        {"tool_name": "Bash", "tool_input": {"command": cmd}},
                        repo_root=ROOT,
                        policy=policy,
                    ),
                    {},
                )


if __name__ == "__main__":
    unittest.main()
