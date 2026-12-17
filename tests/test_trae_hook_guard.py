#!/usr/bin/env python3
"""Unit tests for scripts/trae_hook_guard.py and .trae/hooks.json."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import trae_hook_guard as guard  # type: ignore[import-not-found]


class HooksConfigTests(unittest.TestCase):
    def test_hooks_json_matches_trae_spec(self) -> None:
        hooks_path = ROOT / ".trae" / "hooks.json"
        if not hooks_path.is_file():
            self.skipTest(".trae/hooks.json is not present in this checkout")
        data = json.loads(hooks_path.read_text(encoding="utf-8"))
        self.assertEqual(data["version"], 1)

        hooks = data["hooks"]
        self.assertIn("SessionStart", hooks)
        self.assertIn("PreToolUse", hooks)
        self.assertIn("Stop", hooks)

        pre = hooks["PreToolUse"][0]
        self.assertEqual(pre["matcher"], ".*")
        self.assertEqual(pre["hooks"][0]["timeout"], 10)
        self.assertEqual(
            pre["hooks"][0]["command"],
            "python3 scripts/trae_hook_guard.py --event PreToolUse",
        )

        stop = hooks["Stop"][0]
        self.assertEqual(stop["loop_limit"], 20)
        self.assertEqual(stop["hooks"][0]["timeout"], 120)
        self.assertEqual(
            stop["hooks"][0]["command"],
            "python3 scripts/trae_hook_guard.py --event Stop",
        )

        start = hooks["SessionStart"][0]
        self.assertEqual(
            start["hooks"][0]["command"],
            "python3 scripts/trae_hook_guard.py --event SessionStart",
        )


class SessionStartTests(unittest.TestCase):
    def test_session_start_injects_redlines_and_four_lane_rules(self) -> None:
        out = guard.format_session_start_output()
        hook_out = out["hookSpecificOutput"]
        self.assertEqual(hook_out["hookEventName"], "SessionStart")
        ctx = hook_out["additionalContext"]
        for needle in (
            "sorry",
            "axiom",
            "agent:ready",
            "lane:agent-N",
            "status:in-progress",
            "human:architecture",
        ):
            self.assertIn(needle, ctx)


class PreToolUseTests(unittest.TestCase):
    def test_blocks_dangerous_shell_commands(self) -> None:
        dangerous = [
            "rm -rf /",
            "rm -rf ~",
            "rm -rf $HOME/work",
            "git push --force origin feat/x",
            "git push -f origin feat/x",
            "git push --force-with-lease origin feat/x",
            "git push origin main",
            "git push origin HEAD:master",
            "git reset --hard HEAD~1",
            "gh pr merge 42 --squash",
        ]
        for cmd in dangerous:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"command": cmd}})
            self.assertEqual(verdict["decision"], "block", msg=f"expected block for {cmd}")
            formatted = guard.format_pre_tool_use_output(verdict)
            self.assertEqual(
                formatted["hookSpecificOutput"]["permissionDecision"], "deny"
            )

    def test_allows_safe_shell_commands(self) -> None:
        safe = [
            "lake build FermixFormalCore",
            "git push -u origin feat/mvs-proof",
            "python3 scripts/verify_ssot.py",
        ]
        for cmd in safe:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"command": cmd}})
            self.assertEqual(verdict["decision"], "allow", msg=f"expected allow for {cmd}")
            self.assertEqual(guard.format_pre_tool_use_output(verdict), {})

    def test_blocks_protected_paths(self) -> None:
        protected = [
            "TODO.md",
            "./todo.md",
            ".trae/hooks.json",
            ".github/workflows/guards.yml",
            "lakefile.lean",
            "lakefile.toml",
            "lean-toolchain",
            "scripts/trae_hook_guard.py",
            "scripts/verify_ssot.py",
        ]
        for path in protected:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"file_path": path}})
            self.assertEqual(verdict["decision"], "block", msg=f"expected block for {path}")
            formatted = guard.format_pre_tool_use_output(verdict)
            self.assertEqual(
                formatted["hookSpecificOutput"]["permissionDecision"], "deny"
            )

    def test_blocks_absolute_protected_path_in_repo(self) -> None:
        verdict = guard.evaluate_pre_tool_use(
            {"tool_input": {"file_path": "/repo/scripts/check_axioms.py"}},
            cwd="/repo",
        )
        self.assertEqual(verdict["decision"], "block")

    def test_allows_lean_proof_and_doc_paths(self) -> None:
        allowed = [
            "FermixFormal/MVS.lean",
            "docs/architecture.md",
            "tests/test_fmx_tv.py",
        ]
        for path in allowed:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"file_path": path}})
            self.assertEqual(verdict["decision"], "allow", msg=f"expected allow for {path}")
            self.assertEqual(guard.format_pre_tool_use_output(verdict), {})


class StopHookScheduleAndGateTests(unittest.TestCase):
    def test_schedule_windows_beijing_time(self) -> None:
        # Monday 10:00 BJT -> peak
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-14T10:00:00+08:00")
            )["mode"],
            "peak",
        )
        # Monday 15:30 BJT -> peak
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-14T15:30:00+08:00")
            )["mode"],
            "peak",
        )
        # Monday 08:45 BJT -> wrap_up
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-14T08:45:00+08:00")
            )["mode"],
            "wrap_up",
        )
        # Monday 13:45 BJT -> wrap_up
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-14T13:45:00+08:00")
            )["mode"],
            "wrap_up",
        )
        # Monday 21:00 BJT -> off_peak
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-14T21:00:00+08:00")
            )["mode"],
            "off_peak",
        )
        # Saturday 10:30 BJT -> off_peak
        self.assertEqual(
            guard.get_trae_schedule_window(
                guard.resolve_hook_now("2026-12-19T10:30:00+08:00")
            )["mode"],
            "off_peak",
        )

    def test_peak_allows_immediately(self) -> None:
        verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] unfinished item\n",
            now="2026-12-14T10:30:00+08:00",
            git_state={"dirty": True, "unpushed": True},
            gate_result={"ok": False, "summary": "failed"},
        )
        self.assertEqual(verdict["decision"], "allow")
        self.assertEqual(guard.format_stop_output(verdict), {})

    def test_wrap_up_blocks_only_when_dirty_or_unpushed(self) -> None:
        dirty_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] unfinished item\n",
            now="2026-12-14T08:45:00+08:00",
            git_state={"dirty": True, "unpushed": False},
        )
        self.assertEqual(dirty_verdict["decision"], "block")

        clean_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] unfinished item\n",
            now="2026-12-14T08:45:00+08:00",
            git_state={"dirty": False, "unpushed": False},
        )
        self.assertEqual(clean_verdict["decision"], "allow")

    def test_off_peak_blocks_on_pending_tasks_gate_failure_or_dirty_git(self) -> None:
        pending_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] prove theorem foo\n",
            now="2026-12-14T22:00:00+08:00",
            source="Issue #12",
            tracker_kind="issue",
        )
        self.assertEqual(pending_verdict["decision"], "block")
        self.assertIn("prove theorem foo", pending_verdict["reason"])

        gate_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [x] done\n",
            now="2026-12-14T22:00:00+08:00",
            gate_result={"ok": False, "summary": "verify_ssot 退出码 1"},
        )
        self.assertEqual(gate_verdict["decision"], "block")
        self.assertIn("verify_ssot", gate_verdict["reason"])

        dirty_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [x] done\n",
            now="2026-12-14T22:00:00+08:00",
            git_state={"dirty": False, "unpushed": True},
            gate_result={"ok": True},
        )
        self.assertEqual(dirty_verdict["decision"], "block")

        clean_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [x] done\n",
            now="2026-12-14T22:00:00+08:00",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
        )
        self.assertEqual(clean_verdict["decision"], "allow")
        self.assertEqual(guard.format_stop_output(clean_verdict), {})

    def test_api_fallback_fetches_pr_or_issue(self) -> None:
        calls: list[str] = []

        def fake_fetch(url: str, headers: dict[str, str], timeout: float) -> object:
            calls.append(url)
            self.assertIn("Authorization", headers)
            if "/pulls?" in url:
                return [{"number": 7, "body": "## Tasks\n- [ ] finish proof\n"}]
            return None

        tracker = guard.fetch_github_tracker_via_api(
            owner="fermix-lang",
            repo="fermix-formal",
            branch="feat/mvs",
            token="dummy",
            fetch_json=fake_fetch,
        )
        self.assertIsNotNone(tracker)
        assert tracker is not None
        self.assertEqual(tracker["source"], "PR #7")
        self.assertEqual(tracker["tracker_kind"], "pr")
        self.assertEqual(len(calls), 1)


    def test_ci_watchman_blocks_failing_ci_and_classifies_rollup(self) -> None:
        failed, pending = guard.classify_ci_rollup(
            [
                {"name": "CI Build", "status": "COMPLETED", "conclusion": "FAILURE"},
                {"name": "Lint", "status": "IN_PROGRESS", "conclusion": ""},
                {"name": "Docs", "status": "COMPLETED", "conclusion": "SUCCESS"},
            ]
        )
        self.assertEqual(failed, ["CI Build"])
        self.assertEqual(pending, ["Lint"])

        verdict = guard.evaluate_stop_hook(
            "- [x] done",
            now="2026-12-16T22:00:00+08:00",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": False, "summary": "PR #1 有 1 项 CI 检查失败：CI Build"},
        )
        self.assertEqual(verdict["decision"], "block")
        self.assertIn("CI Build", verdict["reason"])

class CliSmokeTests(unittest.TestCase):
    def test_cli_session_start_and_pre_tool_use_and_stop(self) -> None:
        script = str(ROOT / "scripts" / "trae_hook_guard.py")
        env = dict(os.environ)
        env["TRAE_HOOK_NOW"] = "2026-12-14T10:30:00+08:00"
        env["TRAE_HOOK_SKIP_LOCAL_GATE"] = "1"

        res_start = subprocess.run(
            [sys.executable, script, "--event", "SessionStart"],
            input="{}",
            text=True,
            capture_output=True,
            check=True,
            env=env,
        )
        start_data = json.loads(res_start.stdout)
        self.assertEqual(
            start_data["hookSpecificOutput"]["hookEventName"], "SessionStart"
        )

        res_deny = subprocess.run(
            [sys.executable, script, "--event", "PreToolUse"],
            input=json.dumps({"tool_input": {"file_path": "lakefile.lean"}}),
            text=True,
            capture_output=True,
            check=True,
            env=env,
        )
        deny_data = json.loads(res_deny.stdout)
        self.assertEqual(
            deny_data["hookSpecificOutput"]["permissionDecision"], "deny"
        )

        res_stop = subprocess.run(
            [sys.executable, script, "--event", "Stop"],
            input="{}",
            text=True,
            capture_output=True,
            check=True,
            env=env,
        )
        self.assertEqual(json.loads(res_stop.stdout), {})


if __name__ == "__main__":
    unittest.main()
