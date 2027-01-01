#!/usr/bin/env python3
"""Block credentials and stray scratch files from entering this repository.

Two independent guards, both cheap and both deliberately blunt:

1. Content guard.  Any text file that looks like it carries a credential is
   refused (`access_token`, `pending_secret`, `Bearer <credential>`, GitHub,
   AWS and Slack token prefixes, PEM private keys).
2. Layout guard.  Scratch files belong outside the repository, so a `.json`
   file at the repository root is refused unless it is one of the allowlisted
   files (`lake-manifest.json`, `.zenodo.json`).  Symlinks
   and root `TODO.md` are refused outright.

Usage:
    python3 scripts/check_no_secrets.py --staged   # pre-commit: index only
    python3 scripts/check_no_secrets.py --tree     # CI: every tracked file
    python3 scripts/check_no_secrets.py --paths a.json b.txt
"""

from __future__ import annotations

import os
import re
import subprocess
import sys

ALLOWED_ROOT_JSON = {"lake-manifest.json", ".zenodo.json"}

FORBIDDEN_NAMES = re.compile(
    r"""^(
        \.submit.*\.json | \.verify.*\.json | \.status\.json |
        \.tag_resp\.json | \.gist_resp\.json | \.review\.json | st\.json |
        HANDOFF.*\.md | TODO\.md
    )$""",
    re.VERBOSE,
)

FORBIDDEN_PATH_PREFIXES = (".aixiv-notes/", "scratch/")

SECRET_PATTERNS = [
    (re.compile(r"access_token"), "contains `access_token`"),
    (re.compile(r"pending_secret"), "contains `pending_secret`"),
    (re.compile(r"Bearer\s+\S{8,}"), "contains a `Bearer <credential>` header"),
    (re.compile(r"\bgh[pousr]_[A-Za-z0-9]{20,}"), "contains a GitHub token"),
    (re.compile(r"\bgithub_pat_[A-Za-z0-9_]{20,}"), "contains a fine-grained GitHub token"),
    (re.compile(r"\bAKIA[0-9A-Z]{16}\b"), "contains an AWS access key id"),
    (re.compile(r"\bxox[baprs]-[A-Za-z0-9-]{10,}"), "contains a Slack token"),
    (re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----"), "contains a private key"),
]

SELF_REFERENTIAL = {"AGENTS.md", "scripts/check_no_secrets.py"}
KEYWORD_RULES = {
    "contains `access_token`",
    "contains `pending_secret`",
    "contains a `Bearer <credential>` header",
}

MAX_BYTES = 2 * 1024 * 1024


def git(*args: str) -> list[str]:
    out = subprocess.run(
        ["git", *args], check=True, capture_output=True, text=True
    ).stdout
    return [line for line in out.splitlines() if line]


def staged_paths() -> list[str]:
    return git("diff", "--cached", "--name-only", "--diff-filter=ACMR")


def tracked_paths() -> list[str]:
    return git("ls-files")


def read_text(path: str) -> str | None:
    try:
        with open(path, "rb") as handle:
            raw = handle.read(MAX_BYTES)
    except OSError:
        return None
    if b"\x00" in raw[:4096]:
        return None
    return raw.decode("utf-8", errors="replace")


def problems_for(path: str) -> list[str]:
    reasons: list[str] = []
    norm_path = path.replace("\\", "/")
    name = norm_path.rsplit("/", 1)[-1]

    if FORBIDDEN_NAMES.match(name):
        reasons.append("is a forbidden scratch/handoff/TODO file")

    if any(norm_path.startswith(prefix) for prefix in FORBIDDEN_PATH_PREFIXES):
        reasons.append("is inside a forbidden scratch/handoff directory")

    if norm_path.count("/") == 0 and norm_path.endswith(".json") and norm_path not in ALLOWED_ROOT_JSON:
        reasons.append(
            "is a root-level .json that is not one of "
            + ", ".join(sorted(ALLOWED_ROOT_JSON))
        )

    if os.path.islink(path):
        reasons.append("is a symlink")

    text = read_text(path)
    if text is not None:
        exempt = norm_path in SELF_REFERENTIAL
        for pattern, reason in SECRET_PATTERNS:
            if exempt and reason in KEYWORD_RULES:
                continue
            if pattern.search(text):
                reasons.append(reason)
    return reasons


def main(argv: list[str]) -> int:
    if "--staged" in argv:
        paths = staged_paths()
        scope = "staged"
    elif "--tree" in argv:
        paths = tracked_paths()
        scope = "tracked"
    elif "--paths" in argv:
        paths = argv[argv.index("--paths") + 1 :]
        if not paths:
            print(
                "check_no_secrets: --paths requires at least one path argument",
                file=sys.stderr,
            )
            return 2
        for path in paths:
            if not path:
                print(
                    "check_no_secrets: --paths received an empty path argument",
                    file=sys.stderr,
                )
                return 2
            if path.startswith("-"):
                print(
                    f"check_no_secrets: unexpected flag after --paths: {path}",
                    file=sys.stderr,
                )
                return 2
            if not os.path.lexists(path):
                print(
                    f"check_no_secrets: path does not exist: {path}",
                    file=sys.stderr,
                )
                return 2
            if not os.path.islink(path) and os.path.isdir(path):
                print(
                    f"check_no_secrets: path is a directory, expected a file: {path}",
                    file=sys.stderr,
                )
                return 2
        scope = "given"
    else:
        print(__doc__)
        return 2

    failures: list[tuple[str, list[str]]] = []
    for path in paths:
        reasons = problems_for(path)
        if reasons:
            failures.append((path, reasons))

    if failures:
        print(f"Refusing {len(failures)} file(s) from the {scope} set:\n", file=sys.stderr)
        for path, reasons in failures:
            print(f"  {path}", file=sys.stderr)
            for reason in reasons:
                print(f"      - {reason}", file=sys.stderr)
        print(
            "\nScratch responses, tokens and one-off .json files belong outside the "
            "repository.\nSee AGENTS.md, rule 2.",
            file=sys.stderr,
        )
        return 1

    print(f"check_no_secrets: {len(paths)} {scope} file(s) clean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
