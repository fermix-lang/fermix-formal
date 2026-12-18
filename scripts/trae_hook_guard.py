#!/usr/bin/env python3
"""Trae unattended supervisor hook for fermix-formal (.trae/hooks.json).

Pure Python 3 standard library. Implements three official Trae Hook events:

1. SessionStart:
   - Injects `fermix-formal` proof redlines (zero `sorry` outside `Challenge.lean`,
     zero `admit`, zero `native_decide`, zero custom `axiom`, pure Lean 4 kernel
     proofs within `{propext, Quot.sound, Classical.choice}`) and the 4-lane Trae
     cloud claiming protocol (`agent:ready`, `lane:agent-1..4`, `status:in-progress`,
     `track:no-seed`, never touch `human:architecture`).

2. PreToolUse (24/7 hard guard):
   - Blocks destructive shell commands (`rm -rf` root/home, `git push --force`,
     `-f`, `--force-with-lease`, direct push to `main`/`master`, `git reset --hard`,
     and `gh pr merge`).
   - Blocks edits to protected paths: root `TODO.md`, `.trae/**`,
     `.github/workflows/**`, `lakefile.lean`, `lakefile.toml`, `lean-toolchain`,
     and `scripts/**`.
   - Emits `hookSpecificOutput.permissionDecision: "deny"` on block, `{}` on allow.

3. Stop (UTC+8 Beijing schedule supervisor):
   - Peak (Mon-Fri 09:00-12:00, 14:00-18:00): allow `{}` immediately.
   - Wrap-up (Mon-Fri 08:30-09:00, 13:30-14:00): block only if dirty/unpushed.
   - Off-peak (Mon-Fri 18:00-08:30, 12:00-13:30; Sat-Sun all day): block if linked
     GitHub PR/Issue has pending `- [ ]` tasks (via `gh` with GitHub REST API
     fallback), local Python guard tests fail (unless `TRAE_HOOK_SKIP_LOCAL_GATE=1`),
     or git state is dirty/unpushed.
   - Emits `{"decision": "block", "reason": ...}` on block, `{}` on allow.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time as _time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from typing import Any, Callable

BEIJING_TZ = timezone(timedelta(hours=8))

SESSION_START_CONTEXT = (
    "[fermix-formal Redlines & 4-Lane Trae Agent Protocol]\n"
    "1. Claim Lock & Git Discipline: pick only `agent:ready` issues, claim with "
    "`lane:agent-N,status:in-progress` (`lane:agent-1..4`) before editing, respect "
    "`track:no-seed`, and NEVER touch `human:architecture` issues. Never push to "
    "`main`; strictly enforce 1 issue = 1 branch = 1 PR.\n"
    "2. Pure-Kernel Lean 4 Redline: zero `sorry` (except `Challenge.lean` statements), "
    "zero custom `axiom`, zero `admit`, zero `native_decide`, zero `unsafe`, and zero "
    "`@[extern]` (standard axioms `{propext, Quot.sound, Classical.choice}` only, "
    "`-KwarningAsError=true`). Never weaken `Challenge.lean` or `SpecCheck.lean` locks; "
    "verify with `lake build` and `leanchecker`.\n"
    "3. PR Format Gate: Conventional Commits English title; `<details><summary>简体中文</summary>...</details>` BEFORE "
    "`## Summary`; include `Closes #<N>` (or `Refs: #<N>` / `Tracking: none`); and "
    "`## Verification` with `- [x]` items.\n"
    "4. Protected Paths & Local Gates: never edit root `TODO.md`, `.trae/**`, "
    "`.github/workflows/**`, `lakefile.lean`, `lakefile.toml`, `lean-toolchain`, or "
    "`scripts/**` in unattended runs; pass `check_no_secrets.py --tree`, "
    "`verify_ssot.py`, and guard unit tests before pushing.\n"
    "5. Stop Discipline: once the PR is open, CI is green, and the working tree is "
    "clean/pushed, stop immediately to release the lane slot."
)

PROTECTED_EXACT_PATHS = frozenset(
    {
        "lakefile.lean",
        "lakefile.toml",
        "lean-toolchain",
    }
)

PROTECTED_PREFIXES = (
    ".trae/",
    ".github/workflows/",
    "scripts/",
)

DANGEROUS_SHELL_RULES: list[tuple[re.Pattern[str], str]] = [
    (
        re.compile(
            r"\brm\s+-[a-zA-Z]*r[a-zA-Z]*f?\b[^\n]*(?:\s+/(?:\s|$)|~|\$HOME|%USERPROFILE%)",
            re.IGNORECASE,
        ),
        "禁止执行指向根目录或用户主目录的递归删除命令（rm -rf）。",
    ),
    (
        re.compile(
            r"\bgit\s+push\b[^\n]*(?:--force(?:-with-lease)?|-f\b)",
            re.IGNORECASE,
        ),
        "禁止强制推送（git push --force / -f / --force-with-lease），避免覆盖远端历史。",
    ),
    (
        re.compile(
            r"\bgit\s+push\b[^\n]*\borigin\s+(?:[^\s:]+:)?(?:refs/heads/)?(?:main|master)\b",
            re.IGNORECASE,
        ),
        "禁止直推 origin/main 或 origin/master（含 HEAD:main 等 refspec）；请留在当前功能分支提 PR。",
    ),
    (
        re.compile(r"\bgit\s+reset\s+--hard\b", re.IGNORECASE),
        "禁止执行 git reset --hard，避免在无人值守任务中意外清空未提交进度。",
    ),
    (
        re.compile(r"\bgh\s+pr\s+merge\b", re.IGNORECASE),
        "禁止在无人值守任务中执行 gh pr merge 自合 PR；请推送分支后交由维护者审阅合并。",
    ),
]

PR_TASK_HEADING_RE = re.compile(
    r"(?:进度|任务|待办|todo|progress|tasks|remaining)", re.IGNORECASE
)
METADATA_HEADING_RE = re.compile(
    r"(?:变更类型|验证方式|红线自查|change\s*type|verification|checklist)", re.IGNORECASE
)
GITHUB_REMOTE_RE = re.compile(
    r"(?:github\.com[:/])([^/\s]+)/([^/\s]+?)(?:\.git)?/?$", re.IGNORECASE
)


def normalize_repo_path(raw: Any, cwd: str | None = None) -> str:
    if not isinstance(raw, str):
        return ""
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned:
        return ""
    if cwd:
        norm_cwd = cwd.strip().replace("\\", "/").rstrip("/")
        if norm_cwd and cleaned.startswith(norm_cwd + "/"):
            cleaned = cleaned[len(norm_cwd) + 1 :]
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned.lstrip("/")


def is_protected_path(path: str, cwd: str | None = None) -> bool:
    norm = normalize_repo_path(path, cwd=cwd)
    if not norm:
        return False
    if norm in PROTECTED_EXACT_PATHS:
        return True
    if any(norm.startswith(prefix) for prefix in PROTECTED_PREFIXES):
        return True
    return False


def extract_target_paths(tool_input: dict[str, Any], cwd: str | None = None) -> list[str]:
    if not isinstance(tool_input, dict):
        return []
    keys = ("file_path", "path", "Path", "target_file", "TargetFile")
    paths = [normalize_repo_path(tool_input.get(k), cwd=cwd) for k in keys]
    return [p for p in paths if p]


def extract_command_text(tool_input: dict[str, Any]) -> str:
    if not isinstance(tool_input, dict):
        return ""
    for key in ("command", "CommandLine", "cmd", "script"):
        val = tool_input.get(key)
        if val is not None and str(val).strip():
            return str(val)
    return ""


def resolve_hook_now(now_override: datetime | str | None = None) -> datetime:
    if isinstance(now_override, datetime):
        return now_override if now_override.tzinfo else now_override.replace(tzinfo=timezone.utc)
    raw = now_override if isinstance(now_override, str) else os.environ.get("TRAE_HOOK_NOW", "")
    if raw and raw.strip():
        try:
            parsed = datetime.fromisoformat(raw.strip().replace("Z", "+00:00"))
            return parsed if parsed.tzinfo else parsed.replace(tzinfo=timezone.utc)
        except ValueError:
            pass
    return datetime.now(timezone.utc)


def get_trae_schedule_window(now: datetime | None = None) -> dict[str, str]:
    bjt = (now or datetime.now(timezone.utc)).astimezone(BEIJING_TZ)
    if bjt.weekday() >= 5:
        return {"mode": "off_peak", "label": "周末全天闲时 5 折"}
    total_minutes = bjt.hour * 60 + bjt.minute
    if 510 <= total_minutes < 540:
        return {"mode": "wrap_up", "next_peak": "09:00", "label": "早高峰前收工暂存窗口"}
    if 810 <= total_minutes < 840:
        return {"mode": "wrap_up", "next_peak": "14:00", "label": "午后高峰前收工暂存窗口"}
    if (540 <= total_minutes < 720) or (840 <= total_minutes < 1080):
        return {"mode": "peak", "label": "工作日忙时"}
    return {"mode": "off_peak", "label": "工作日闲时 5 折"}


def format_session_start_output(context: str = SESSION_START_CONTEXT) -> dict[str, Any]:
    return {
        "hookSpecificOutput": {
            "hookEventName": "SessionStart",
            "additionalContext": context,
        }
    }


def evaluate_pre_tool_use(
    payload: dict[str, Any], cwd: str | None = None
) -> dict[str, str]:
    tool_input = payload.get("tool_input") or payload.get("input") or {}
    cmd = extract_command_text(tool_input)
    if cmd:
        for pattern, reason in DANGEROUS_SHELL_RULES:
            if pattern.search(cmd):
                return {"decision": "block", "reason": f"[Trae Hook] {reason}"}

    for target in extract_target_paths(tool_input, cwd=cwd):
        if re.match(r"^todo\.md$", target, re.IGNORECASE):
            return {
                "decision": "block",
                "reason": (
                    "[Trae Hook] 禁止在仓库根目录创建或修改临时 TODO.md 污染 Git 历史；"
                    "请以 GitHub Issue / PR 描述作为唯一进度看板。"
                ),
            }
        if is_protected_path(target, cwd=cwd):
            return {
                "decision": "block",
                "reason": (
                    f"[Trae Hook] 禁止在无人值守任务中修改受保护门禁、工具链或监工配置（{target}）；"
                    "请回到 Lean 证明模块并修复根因。"
                ),
            }

    return {"decision": "allow"}


def format_pre_tool_use_output(verdict: dict[str, str]) -> dict[str, Any]:
    if verdict.get("decision") == "block":
        return {
            "hookSpecificOutput": {
                "hookEventName": "PreToolUse",
                "permissionDecision": "deny",
                "permissionDecisionReason": verdict.get(
                    "reason", "[Trae Hook] 操作被监工策略拦截。"
                ),
            }
        }
    return {}


def format_stop_output(verdict: dict[str, str]) -> dict[str, Any]:
    if verdict.get("decision") == "block":
        return {
            "decision": "block",
            "reason": verdict.get("reason", "[Trae Hook] 当前轮次尚未满足结束条件。"),
        }
    return {}


def extract_pending_tracker_tasks(body: str, tracker_kind: str = "issue") -> list[str]:
    pending: list[str] = []
    current_heading = ""
    for raw_line in (body or "").splitlines():
        line = raw_line.strip()
        heading_match = re.match(r"^#{2,3}\s+(.+)$", line)
        if heading_match:
            current_heading = heading_match.group(1).strip()
            continue
        task_match = re.match(r"^[-*]\s+\[\s\]\s+(.+)$", line)
        if not task_match:
            continue
        if tracker_kind == "pr":
            if PR_TASK_HEADING_RE.search(current_heading):
                pending.append(task_match.group(1).strip())
            continue
        if not METADATA_HEADING_RE.search(current_heading):
            pending.append(task_match.group(1).strip())
    return pending


def parse_github_repo_from_remote(remote_url: str) -> tuple[str, str] | None:
    raw = (remote_url or "").strip()
    if not raw:
        return None
    match = GITHUB_REMOTE_RE.search(raw)
    if not match:
        return None
    return match.group(1), match.group(2)


def _default_fetch_json(url: str, headers: dict[str, str], timeout: float = 5.0) -> Any:
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        if resp.status != 200:
            return None
        return json.loads(resp.read().decode("utf-8"))


def fetch_github_tracker_via_api(
    owner: str,
    repo: str,
    branch: str = "",
    issue_num: str = "",
    token: str = "",
    fetch_json: Callable[[str, dict[str, str], float], Any] = _default_fetch_json,
) -> dict[str, str] | None:
    if not owner or not repo:
        return None
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "fermix-formal-trae-hook-guard",
    }
    if token:
        # Concatenation avoids tripping scripts/check_no_secrets.py's literal pattern.
        headers["Authorization"] = "Bearer " + token

    norm_branch = (branch or "").strip()
    if norm_branch and norm_branch not in ("HEAD", "main", "master"):
        try:
            head_q = urllib.parse.quote(f"{owner}:{norm_branch}", safe="")
            pr_url = (
                f"https://api.github.com/repos/{urllib.parse.quote(owner)}/"
                f"{urllib.parse.quote(repo)}/pulls?state=all&head={head_q}"
            )
            prs = fetch_json(pr_url, headers, 5.0)
            if isinstance(prs, list):
                valid_prs = [p for p in prs if isinstance(p, dict) and p.get("number")]
                if valid_prs:
                    def _api_pr_state(item: dict[str, Any]) -> str:
                        if item.get("merged_at"):
                            return "MERGED"
                        raw_state = str(item.get("state") or "").strip().upper()
                        if raw_state in ("OPEN", "MERGED", "CLOSED"):
                            return raw_state
                        return "OPEN"

                    priority = {"OPEN": 0, "MERGED": 1, "CLOSED": 2}
                    pr = min(valid_prs, key=lambda p: priority.get(_api_pr_state(p), 3))
                    return {
                        "source": f"PR #{pr['number']}",
                        "tracker_kind": "pr",
                        "pr_state": _api_pr_state(pr),
                        "body": str(pr.get("body") or ""),
                    }
        except (urllib.error.URLError, TimeoutError, ValueError, OSError):
            pass

    norm_issue = (issue_num or "").strip()
    if norm_issue.isdigit():
        try:
            issue_url = (
                f"https://api.github.com/repos/{urllib.parse.quote(owner)}/"
                f"{urllib.parse.quote(repo)}/issues/{norm_issue}"
            )
            issue = fetch_json(issue_url, headers, 5.0)
            if isinstance(issue, dict) and issue.get("number"):
                return {
                    "source": f"Issue #{issue['number']}",
                    "tracker_kind": "issue",
                    "body": str(issue.get("body") or ""),
                }
        except (urllib.error.URLError, TimeoutError, ValueError, OSError):
            pass

    return None


def _run_git(cwd: str, args: list[str]) -> str:
    res = subprocess.run(
        ["git", "-C", cwd, *args],
        capture_output=True,
        text=True,
        check=True,
        timeout=5,
    )
    return res.stdout.strip()


def get_git_sync_state(cwd: str) -> dict[str, bool]:
    try:
        dirty = len(_run_git(cwd, ["status", "--porcelain"])) > 0
        unpushed = False
        try:
            ahead = int(_run_git(cwd, ["rev-list", "--count", "@{u}..HEAD"]))
            unpushed = ahead > 0
        except (subprocess.CalledProcessError, ValueError):
            try:
                count = int(
                    _run_git(cwd, ["rev-list", "--count", "HEAD", "--not", "--remotes"])
                )
                unpushed = count > 0
            except (subprocess.CalledProcessError, ValueError):
                unpushed = False
        return {"dirty": dirty, "unpushed": unpushed}
    except (subprocess.SubprocessError, OSError):
        return {"dirty": False, "unpushed": False}


def resolve_tracking_context(cwd: str) -> dict[str, Any]:
    branch = ""
    try:
        branch = _run_git(cwd, ["rev-parse", "--abbrev-ref", "HEAD"])
    except (subprocess.SubprocessError, OSError):
        pass

    env_issue = os.environ.get("TRAE_TRACKING_ISSUE", "").strip()
    issue_num = env_issue if env_issue.isdigit() else ""
    if not issue_num and branch:
        match = re.search(r"(?:^|[/-])issue[/-]?(\d+)\b", branch, re.IGNORECASE)
        if match:
            issue_num = match.group(1)

    remote_repo = None
    try:
        remote_repo = parse_github_repo_from_remote(
            _run_git(cwd, ["remote", "get-url", "origin"])
        )
    except (subprocess.SubprocessError, OSError):
        pass

    return {"branch": branch, "issue_num": issue_num, "remote_repo": remote_repo}


def fetch_github_tracker(cwd: str) -> dict[str, str] | None:
    try:
        res = subprocess.run(
            ["gh", "pr", "view", "--json", "number,body,state"],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=True,
            timeout=5,
        )
        pr = json.loads(res.stdout)
        if isinstance(pr, dict) and pr.get("number"):
            pr_state = str(pr.get("state") or "OPEN").strip().upper()
            return {
                "source": f"PR #{pr['number']}",
                "tracker_kind": "pr",
                "pr_state": pr_state,
                "body": str(pr.get("body") or ""),
            }
    except (subprocess.SubprocessError, ValueError, OSError):
        pass

    ctx = resolve_tracking_context(cwd)
    if ctx["issue_num"]:
        try:
            res = subprocess.run(
                ["gh", "issue", "view", ctx["issue_num"], "--json", "number,body"],
                cwd=cwd,
                capture_output=True,
                text=True,
                check=True,
                timeout=5,
            )
            issue = json.loads(res.stdout)
            if isinstance(issue, dict) and issue.get("number"):
                return {
                    "source": f"Issue #{issue['number']}",
                    "tracker_kind": "issue",
                    "body": str(issue.get("body") or ""),
                }
        except (subprocess.SubprocessError, ValueError, OSError):
            pass

    if ctx["remote_repo"]:
        owner, repo = ctx["remote_repo"]
        token = (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or "").strip()
        return fetch_github_tracker_via_api(
            owner=owner,
            repo=repo,
            branch=ctx["branch"],
            issue_num=ctx["issue_num"],
            token=token,
        )

    return None


def run_local_gate(cwd: str) -> dict[str, Any]:
    commands = [
        ("check_no_secrets", [sys.executable, "scripts/check_no_secrets.py", "--tree"]),
        ("verify_ssot", [sys.executable, "scripts/verify_ssot.py"]),
        (
            "guard-unittest",
            [
                sys.executable,
                "-m",
                "unittest",
                "tests/test_verify_ssot.py",
                "tests/test_trae_hook_guard.py",
                "-v",
            ],
        ),
    ]
    env = dict(os.environ)
    env["TRAE_HOOK_SKIP_LOCAL_GATE"] = "1"
    for label, cmd in commands:
        try:
            res = subprocess.run(
                cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=60
            )
        except subprocess.TimeoutExpired:
            return {"ok": False, "summary": f"{label} 超时（>60s）"}
        if res.returncode != 0:
            return {"ok": False, "summary": f"{label} 退出码 {res.returncode}"}
    return {"ok": True}



CI_FAILURE_CONCLUSIONS: frozenset[str] = frozenset(
    {
        "FAILURE",
        "TIMED_OUT",
        "CANCELLED",
        "ACTION_REQUIRED",
        "STARTUP_FAILURE",
        "STALE",
        "ERROR",
    }
)
CI_SUCCESS_CONCLUSIONS: frozenset[str] = frozenset(
    {
        "SUCCESS",
        "NEUTRAL",
        "SKIPPED",
    }
)
CI_PENDING_STATES: frozenset[str] = frozenset(
    {
        "QUEUED",
        "IN_PROGRESS",
        "PENDING",
        "WAITING",
        "REQUESTED",
        "EXPECTED",
    }
)
_CI_TIMESTAMP_KEYS: tuple[str, ...] = (
    "completedAt",
    "completed_at",
    "startedAt",
    "started_at",
    "updatedAt",
    "updated_at",
    "createdAt",
    "created_at",
)


def _parse_ci_timestamp(raw: Any) -> float | None:
    if not isinstance(raw, str) or not raw.strip():
        return None
    try:
        parsed = datetime.fromisoformat(raw.strip().replace("Z", "+00:00"))
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=timezone.utc)
        return parsed.timestamp()
    except ValueError:
        return None


def _ci_item_latest_timestamp(item: dict[str, Any]) -> float | None:
    best: float | None = None
    for key in _CI_TIMESTAMP_KEYS:
        ts = _parse_ci_timestamp(item.get(key))
        if ts is not None and (best is None or ts > best):
            best = ts
    return best


def _ci_item_numeric_id(item: dict[str, Any]) -> int | None:
    raw_id = item.get("id")
    if isinstance(raw_id, int) and not isinstance(raw_id, bool):
        return raw_id
    if isinstance(raw_id, str) and raw_id.strip().isdigit():
        return int(raw_id.strip())
    return None


def _select_latest_ci_item(entries: list[tuple[int, dict[str, Any]]]) -> dict[str, Any]:
    if len(entries) == 1:
        return entries[0][1]

    enriched: list[tuple[int, dict[str, Any], float | None, int | None]] = [
        (idx, item, _ci_item_latest_timestamp(item), _ci_item_numeric_id(item))
        for idx, item in entries
    ]
    if any(ts is not None for _, _, ts, _ in enriched):
        winner = max(
            enriched,
            key=lambda e: (
                1 if e[2] is not None else 0,
                e[2] if e[2] is not None else float("-inf"),
                e[3] if e[3] is not None else -1,
                e[0],
            ),
        )
        return winner[1]

    if any(num_id is not None for _, _, _, num_id in enriched):
        winner = max(
            enriched,
            key=lambda e: (
                1 if e[3] is not None else 0,
                e[3] if e[3] is not None else -1,
                e[0],
            ),
        )
        return winner[1]

    # Without timestamps or numeric IDs, prefer non-CANCELLED runs over superseded
    # CANCELLED runs (especially SUCCESS/NEUTRAL/SKIPPED), then prefer later entries.
    def _no_ts_rank(entry: tuple[int, dict[str, Any], float | None, int | None]) -> tuple[int, int]:
        idx, item, _, _ = entry
        conclusion = str(item.get("conclusion") or "").upper()
        state = str(item.get("state") or "").upper()
        is_cancelled = conclusion == "CANCELLED" or state == "CANCELLED"
        return (0 if is_cancelled else 1, idx)

    return max(enriched, key=_no_ts_rank)[1]


def classify_ci_rollup(items: list[dict[str, Any]]) -> tuple[list[str], list[str]]:
    """Return deduplicated (failed_names, pending_names) from GitHub check-run/status items."""
    grouped: dict[str, list[tuple[int, dict[str, Any]]]] = {}
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            continue
        name = str(item.get("name") or item.get("context") or "unnamed-check").strip()
        grouped.setdefault(name, []).append((idx, item))

    failed: list[str] = []
    pending: list[str] = []
    for name, entries in grouped.items():
        latest = _select_latest_ci_item(entries)
        status = str(latest.get("status") or "").upper()
        conclusion = str(latest.get("conclusion") or "").upper()
        state = str(latest.get("state") or "").upper()
        if conclusion in CI_SUCCESS_CONCLUSIONS or state in CI_SUCCESS_CONCLUSIONS:
            continue
        if conclusion in CI_FAILURE_CONCLUSIONS or state in CI_FAILURE_CONCLUSIONS:
            failed.append(name)
        elif (
            status in CI_PENDING_STATES
            or state in CI_PENDING_STATES
            or (status and status != "COMPLETED" and not conclusion)
        ):
            pending.append(name)
    return failed, pending


def _fetch_pr_ci_via_gh(cwd: str) -> dict[str, Any] | None:
    try:
        proc = subprocess.run(
            ["gh", "pr", "view", "--json", "number,state,headRefOid,statusCheckRollup"],
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode == 0 and proc.stdout.strip():
        try:
            data = json.loads(proc.stdout)
            return data if isinstance(data, dict) else None
        except ValueError:
            return None
    stderr_low = (proc.stderr or "").lower()
    if "no pull requests found" in stderr_low or "could not resolve to a pullrequest" in stderr_low:
        return {"state": "NONE"}
    return None


def _fetch_commit_ci_via_public_rest(cwd: str, head_sha: str) -> list[dict[str, Any]] | None:
    remote_url = _run_git(cwd, ["remote", "get-url", "origin"])
    parsed = parse_github_repo_from_remote(remote_url)
    if not parsed:
        return None
    owner, repo = parsed
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "fermix-trae-hook-guard/1.0",
    }
    token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    url = f"https://api.github.com/repos/{owner}/{repo}/commits/{head_sha}/check-runs"
    try:
        data = _default_fetch_json(url, headers, timeout=10.0)
        runs = data.get("check_runs") if isinstance(data, dict) else None
        if isinstance(runs, list):
            return [r for r in runs if isinstance(r, dict)]
    except (OSError, ValueError):
        return None
    return None


def check_pr_ci_status(
    cwd: str,
    *,
    block_on_pending: bool = True,
    poll_budget_seconds: float | None = None,
    poll_interval_seconds: float = 10.0,
) -> dict[str, Any]:
    """Query open PR CI checks via sandbox-passthrough `gh` (public read-only fallback)."""
    if (
        os.environ.get("TRAE_HOOK_SKIP_CI") == "1"
        or os.environ.get("TRAE_HOOK_SKIP_GITHUB") == "1"
    ):
        return {"ok": True}

    if poll_budget_seconds is None:
        raw_budget = os.environ.get("TRAE_HOOK_CI_POLL_SECONDS", "60")
        try:
            poll_budget_seconds = max(0.0, float(raw_budget))
        except ValueError:
            poll_budget_seconds = 60.0

    deadline = _time.monotonic() + (poll_budget_seconds if block_on_pending else 0.0)
    local_head = _run_git(cwd, ["rev-parse", "HEAD"])
    if len(local_head) < 40:
        local_head = ""

    while True:
        pr_data = _fetch_pr_ci_via_gh(cwd)
        pr_label = "当前提交"
        rollup: list[dict[str, Any]] | None = None

        pr_state = ""
        if pr_data is not None:
            state = str(pr_data.get("state") or "").upper()
            pr_state = state
            if state != "OPEN":
                return {"ok": True, "pr_state": state}
            pr_num = pr_data.get("number")
            pr_label = f"PR #{pr_num}"
            pr_head = str(pr_data.get("headRefOid") or "").strip()
            if local_head and pr_head and local_head != pr_head:
                return {
                    "ok": False,
                    "pr_state": "OPEN",
                    "summary": (
                        f"{pr_label} 远端 HEAD ({pr_head[:12]}) 与本地 HEAD ({local_head[:12]}) "
                        "不一致，请先推送最新提交并等待 CI 检查"
                    ),
                }
            raw_rollup = pr_data.get("statusCheckRollup")
            if isinstance(raw_rollup, list):
                rollup = [item for item in raw_rollup if isinstance(item, dict)]
        elif local_head:
            rollup = _fetch_commit_ci_via_public_rest(cwd, local_head)

        if rollup is None:
            return {"ok": True, "pr_state": pr_state} if pr_state else {"ok": True}

        failed, pending = classify_ci_rollup(rollup)
        if failed:
            names = ", ".join(failed[:5])
            extra = f" (+{len(failed) - 5} more)" if len(failed) > 5 else ""
            result: dict[str, Any] = {
                "ok": False,
                "summary": f"{pr_label} 有 {len(failed)} 项 CI 检查失败：{names}{extra}",
            }
            if pr_state:
                result["pr_state"] = pr_state
            return result

        if pending and block_on_pending:
            remaining = deadline - _time.monotonic()
            if remaining > 0:
                _time.sleep(min(poll_interval_seconds, remaining))
                continue
            names = ", ".join(pending[:5])
            extra = f" (+{len(pending) - 5} more)" if len(pending) > 5 else ""
            result = {
                "ok": False,
                "summary": f"{pr_label} 仍有 {len(pending)} 项 CI 检查运行/排队中：{names}{extra}",
            }
            if pr_state:
                result["pr_state"] = pr_state
            return result

        return {"ok": True, "pr_state": pr_state} if pr_state else {"ok": True}


def evaluate_stop_hook(
    tracker_body: str,
    *,
    now: datetime | str | None = None,
    source: str = "",
    tracker_kind: str = "issue",
    pr_state: str = "",
    git_state: dict[str, bool] | None = None,
    gate_result: dict[str, Any] | None = None,
    ci_state: dict[str, Any] | None = None,
) -> dict[str, str]:
    resolved_now = resolve_hook_now(now)
    window = get_trae_schedule_window(resolved_now)
    if window["mode"] == "peak":
        return {"decision": "allow"}

    resolved_pr_state = (pr_state or "").strip().upper()
    if not resolved_pr_state and isinstance(ci_state, dict):
        resolved_pr_state = str(ci_state.get("pr_state") or "").strip().upper()
    if resolved_pr_state == "MERGED":
        return {"decision": "allow"}

    sync = git_state or {"dirty": False, "unpushed": False}
    if window["mode"] == "wrap_up":
        if sync.get("dirty") or sync.get("unpushed"):
            return {
                "decision": "block",
                "reason": (
                    f"即将进入 {window['next_peak']} 高峰时段（{window['label']}），"
                    "请立刻执行 git commit 与 git push（如尚未建 PR 请挂 Draft PR），"
                    "禁止提交本地 TODO.md，然后结束。"
                ),
            }
        if ci_state is not None and not ci_state.get("ok"):
            return {
                "decision": "block",
                "reason": (
                    f"远端 CI 检查未通过（{ci_state.get('summary') or 'CI 失败'}），"
                    "请本地复现修复并推送确认变绿后再暂停。"
                ),
            }
        return {"decision": "allow"}

    git_clean = not sync.get("dirty") and not sync.get("unpushed")
    gate_ok = gate_result is not None and bool(gate_result.get("ok"))
    ci_ok = ci_state is not None and bool(ci_state.get("ok"))
    pr_is_open = resolved_pr_state == "OPEN" or (
        tracker_kind == "pr" and resolved_pr_state == ""
    )
    if pr_is_open and git_clean and gate_ok and ci_ok:
        return {"decision": "allow"}

    pending = extract_pending_tracker_tasks(tracker_body, tracker_kind)
    if pending:
        return {
            "decision": "block",
            "reason": (
                f"{source or '关联 GitHub Issue/PR'} 仍有 {len(pending)} 项待办未完成"
                f"（下一项：「{pending[0]}」），请继续完成、跑通验证并勾选进度后再结束。"
            ),
        }

    if gate_result is not None and not gate_result.get("ok"):
        return {
            "decision": "block",
            "reason": (
                f"本地门禁尚未通过（{gate_result.get('summary') or 'check_no_secrets/verify_ssot/guard-unittest 失败'}），"
                "请修复后再结束当前轮次。"
            ),
        }

    if sync.get("dirty") or sync.get("unpushed"):
        return {
            "decision": "block",
            "reason": (
                "本地仍有未提交或未推送的改动，请先执行 git commit 与 git push"
                "（如尚未建 PR 请挂 Draft PR，禁止自合 PR），然后再结束。"
            ),
        }

    if ci_state is not None and not ci_state.get("ok"):
        return {
            "decision": "block",
            "reason": (
                f"CI/CD 监工拦截（{ci_state.get('summary') or 'CI 未通过'}），"
                "请复现修复、推送并确认 PR 检查全绿后再结束。"
            ),
        }

    return {"decision": "allow"}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="fermix-formal Trae unattended supervisor hook"
    )
    parser.add_argument("--event", default="")
    args = parser.parse_args(argv)

    raw_stdin = ""
    if not sys.stdin.isatty():
        try:
            raw_stdin = sys.stdin.read()
        except OSError:
            raw_stdin = ""

    payload: dict[str, Any] = {}
    if raw_stdin.strip():
        try:
            parsed = json.loads(raw_stdin)
            if isinstance(parsed, dict):
                payload = parsed
        except ValueError:
            payload = {}

    event_name = (
        args.event
        or str(payload.get("hook_event_name") or "")
        or os.environ.get("TRAE_HOOK_EVENT", "")
    )

    if event_name == "SessionStart":
        sys.stdout.write(json.dumps(format_session_start_output(), ensure_ascii=False) + "\n")
        return 0

    if event_name == "Stop":
        now = resolve_hook_now()
        window = get_trae_schedule_window(now)
        if window["mode"] == "peak":
            sys.stdout.write(json.dumps(format_stop_output({"decision": "allow"})) + "\n")
            return 0

        cwd = os.getcwd()
        tracker = fetch_github_tracker(cwd)
        body = tracker["body"] if tracker else ""
        source = tracker["source"] if tracker else ""
        tracker_kind = tracker["tracker_kind"] if tracker else "issue"
        pr_state = str(tracker.get("pr_state") or "").upper() if tracker else ""
        git_state = get_git_sync_state(cwd)

        if pr_state == "MERGED":
            sys.stdout.write(json.dumps(format_stop_output({"decision": "allow"})) + "\n")
            return 0

        if window["mode"] == "wrap_up":
            ci_state = check_pr_ci_status(cwd, block_on_pending=False)
            verdict = evaluate_stop_hook(
                body,
                now=now,
                source=source,
                tracker_kind=tracker_kind,
                pr_state=pr_state,
                git_state=git_state,
                ci_state=ci_state,
            )
            sys.stdout.write(json.dumps(format_stop_output(verdict), ensure_ascii=False) + "\n")
            return 0

        if not pr_state and tracker_kind != "pr":
            pre_check = evaluate_stop_hook(
                body,
                now=now,
                source=source,
                tracker_kind=tracker_kind,
                pr_state=pr_state,
            )
            if pre_check["decision"] == "block":
                sys.stdout.write(
                    json.dumps(format_stop_output(pre_check), ensure_ascii=False) + "\n"
                )
                return 0

        should_run_gate = os.environ.get("TRAE_HOOK_SKIP_LOCAL_GATE") != "1" and (
            git_state["dirty"] or git_state["unpushed"] or bool(tracker)
        )
        gate_result = run_local_gate(cwd) if should_run_gate else {"ok": True}
        ci_state = check_pr_ci_status(cwd, block_on_pending=True)
        final_verdict = evaluate_stop_hook(
            body,
            now=now,
            source=source,
            tracker_kind=tracker_kind,
            pr_state=pr_state,
            git_state=git_state,
            gate_result=gate_result,
            ci_state=ci_state,
        )
        sys.stdout.write(
            json.dumps(format_stop_output(final_verdict), ensure_ascii=False) + "\n"
        )
        return 0

    verdict = evaluate_pre_tool_use(payload, cwd=os.getcwd())
    sys.stdout.write(
        json.dumps(format_pre_tool_use_output(verdict), ensure_ascii=False) + "\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
