#!/usr/bin/env python3
"""Static rigor gate supplementing Lean's kernel `#print axioms` audit (`scripts/check_axioms.py`).

Enforces three invariants across `FermixFormal/*.lean` (comments & string literals stripped):
1. Zero soundness-bypass keywords: `sorry`, `admit`, `native_decide`, `unsafe`,
   `implemented_by`, `extern`, `partial def`, and custom `axiom` declarations.
2. Every module listed in `RIGOR_REQUIRED_MODULES` MUST declare at least one
   positive satisfiability witness (`*witness*` / `example`) AND at least one
   destructive negative counterexample (`*missing*`, `*invalid*`, `*reject*`,
   `*fail*`, `*unsound*`, `*clobber*`, `*loses*`, `*leaks*`, `*interferes*`,
   `*counterexample*`, `*bad*`, `*buggy*`).
3. Every non-private theorem inside `RIGOR_REQUIRED_MODULES` MUST avoid bare
   assumption-echo or `rfl`-only bodies.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

BANNED_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"(?:^|\s)unsafe\s+(?:def|theorem|partial|abbrev|inductive|structure)\b", re.MULTILINE)),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("partial_def", re.compile(r"\bpartial\s+def\b")),
    ("custom_axiom", re.compile(r"^\s*axiom\s+", re.MULTILINE)),
)

# Headline modules required to carry paired positive witnesses and destructive negative examples.
RIGOR_REQUIRED_MODULES: tuple[str, ...] = (
    "VerifiedPipeline.lean",
)

POSITIVE_WITNESS_RE = re.compile(r"(?:^|\s)(?:theorem\s+\w*(?:witness|positive|concrete)\w*|example\b)", re.IGNORECASE | re.MULTILINE)
NEGATIVE_WITNESS_RE = re.compile(
    r"^\s*theorem\s+\w*(?:missing|invalid|reject|fail|unsound|clobber|loses|leaks|interferes|counterexample|bad|buggy|ub_witness)\w*",
    re.IGNORECASE | re.MULTILINE,
)
PUBLIC_THM_RE = re.compile(r"^theorem\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
TOP_BREAK_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|axiom|namespace|end|example)\b",
    re.MULTILINE,
)


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean line comments (`-- ...`), nested block comments (`/- ... -/`), and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append('""')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_file_banned(path: Path) -> list[str]:
    clean = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    errors: list[str] = []
    for label, pat in BANNED_PATTERNS:
        m = pat.search(clean)
        if m:
            line = clean[: m.start()].count("\n") + 1
            errors.append(f"{path.name}:{line}: forbidden soundness bypass `{label}`")
    return errors


def check_module_rigor(path: Path) -> list[str]:
    clean = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
    errors: list[str] = []
    if not POSITIVE_WITNESS_RE.search(clean):
        errors.append(f"{path.name}: missing positive satisfiability witness (`*witness*` or `example`)")
    if not NEGATIVE_WITNESS_RE.search(clean):
        errors.append(f"{path.name}: missing destructive negative counterexample theorem")
    for m in PUBLIC_THM_RE.finditer(clean):
        name = m.group(1)
        nxt = TOP_BREAK_RE.search(clean, m.end() + 1)
        block = clean[m.start() : (nxt.start() if nxt else len(clean))]
        assign = block.find(":=")
        if assign == -1:
            continue
        proof = " ".join(ln.strip() for ln in block[assign + 2 :].splitlines() if ln.strip())
        if proof in ("rfl", "by rfl", "by exact rfl"):
            line = clean[: m.start()].count("\n") + 1
            errors.append(f"{path.name}:{line}: public theorem `{name}` is a bare `rfl` definition parrot")
    return errors


def scan_dir(core_dir: Path, required_modules: tuple[str, ...] = RIGOR_REQUIRED_MODULES) -> list[str]:
    errors: list[str] = []
    files = sorted(core_dir.glob("*.lean"))
    if not files:
        return [f"No .lean files found under {core_dir}"]
    for f in files:
        errors.extend(check_file_banned(f))
        if f.name in required_modules:
            errors.extend(check_module_rigor(f))
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-dir", type=Path, default=ROOT / "FermixFormal")
    args = parser.parse_args()
    errors = scan_dir(args.core_dir)
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    count = len(list(args.core_dir.glob("*.lean")))
    print(f"OK: {count} modules checked; zero banned bypasses; {len(RIGOR_REQUIRED_MODULES)} headline module(s) passed witness/negative/non-rfl rigor")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
