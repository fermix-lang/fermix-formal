#!/usr/bin/env python3
"""Standalone verifier for `fermix1 emit-lean` proof-obligation `.lean` files.

Split Lean schema contract:
- `lean_obligation_schema: fmx-lean-v1` — standalone proof-obligation `.lean` files
  emitted by `fermix1 emit-lean` (verified by this script; strictly zero `import`s).
- `lean_bridge_schema: fmx-lean-v2` — implementation-level functional extraction bridge
  modules (distinct schema; verified via `bridge/verify_bridge.py`, NOT this script).

Zero third-party dependencies.  Validates that an emitted `fmx-lean-v1` proof-obligation file:
1. Declares the `lean_obligation_schema: fmx-lean-v1` header (`-- fermix1 emit-lean schema: fmx-lean-v1`);
2. Has zero `import` statements (strictly zero external dependencies);
3. Contains zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations;
4. Type-checks cleanly with `lean -D warningAsError=true`;
5. Uses only axioms within `{propext, Quot.sound, Classical.choice}` for every `#print axioms`.

Usage:
    python3 scripts/verify_emitted_lean.py path/to/obligation.lean
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

LEAN_OBLIGATION_SCHEMA = "fmx-lean-v1"
LEAN_BRIDGE_SCHEMA = "fmx-lean-v2"
SCHEMA_MARKER = f"-- fermix1 emit-lean schema: {LEAN_OBLIGATION_SCHEMA}"
BRIDGE_SCHEMA_MARKER = f"-- fermix1 emit-lean schema: {LEAN_BRIDGE_SCHEMA}"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
AXIOM_LINE = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.DOTALL,
)


AXIOM_DECL_RE = re.compile(
    r"(?:^[ \t]*|;\s*|\bin\s+|\bwhere\s+|\bmutual\s+|\)\s*|\]\s*)"
    r"(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|unsafe|scoped|local|meta)\s+)*"
    r"axiom\b",
    re.MULTILINE,
)
IMPORT_DECL_RE = re.compile(
    r"(?:^[ \t]*|;\s*|\bin\s+)"
    r"(?:(?:public|private|meta|all)\s+)*"
    r"import\b",
    re.MULTILINE,
)
THEOREM_DECL_RE = re.compile(
    r"(?:^[ \t]*|;\s*)"
    r"(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|scoped|local)\s+)*"
    r"(?:theorem|lemma)\s+([^\s:({\[]+)",
    re.MULTILINE,
)
DISALLOWED_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
FORBIDDEN_KEYWORDS = (
    "sorry",
    "admit",
    "native_decide",
    "axiom",
    "partial",
    "unsafe",
    "opaque",
    "implemented_by",
    "extern",
    "run_cmd",
    "elab",
    "macro",
    "syntax",
    "initialize",
    "builtin_initialize",
)
FORBIDDEN_DIRECTIVES_RE = re.compile(r"(?:^[ \t]*|;\s*)#eval\b", re.MULTILINE)
_CHAR_LITERAL_RE = re.compile(
    r"'(?:"
    r"\\(?:['\"\\nrt0]|x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|u\{[0-9A-Fa-f]+\}|U[0-9A-Fa-f]{8})"
    r"|[^'\\\n]"
    r")'"
)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_?!'»"


def strip_comments(src: str) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments.

    Handles double-quoted strings (including escapes), raw strings
    (`r#*"..."#*`), and `Char` literals so comment/quote markers inside them
    do not corrupt comment or string state, while preserving identifier primes
    (`x'`, `foo'`) and all newline characters for accurate line numbers.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if src.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if src.startswith("--", i):
            nl = src.find("\n", i)
            i = n if nl < 0 else nl
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if src[i] == "r" and (i == 0 or not _is_ident_char(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if hashes >= 1 and j < n and src[j] == '"':
                closing = '"' + "#" * hashes
                out.append('""')
                k = j + 1
                end = src.find(closing, k)
                if end < 0:
                    out.extend("\n" for ch in src[k:] if ch == "\n")
                    i = n
                else:
                    out.extend("\n" for ch in src[k:end] if ch == "\n")
                    i = end + len(closing)
                continue
        if src[i] == "'" and (i == 0 or not _is_ident_char(src[i - 1])):
            m = _CHAR_LITERAL_RE.match(src, i)
            if m is not None:
                out.append("''")
                i = m.end()
                continue
        if src[i] == '"':
            out.append('""')
            i += 1
            while i < n:
                ch = src[i]
                if ch == "\\":
                    if i + 1 < n and src[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if ch == "\n":
                    out.append("\n")
                    i += 1
                    continue
                if ch == '"':
                    i += 1
                    break
                i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def find_declared_theorems(code: str) -> list[str]:
    """Return every top-level `theorem` / `lemma` name declared in stripped Lean code."""
    seen_names: list[str] = []
    for m in THEOREM_DECL_RE.finditer(code):
        name = m.group(1).strip("«»")
        if name not in seen_names:
            seen_names.append(name)
    return seen_names


def _theorem_covered(declared: str, printed_names: set[str]) -> bool:
    if declared in printed_names:
        return True
    suffix = f".{declared}"
    return any(p.endswith(suffix) for p in printed_names)


def verify_file(path: Path) -> int:
    if not path.is_file():
        print(f"ERROR: file not found: {path}", file=sys.stderr)
        return 1

    raw = path.read_text(encoding="utf-8")
    if BRIDGE_SCHEMA_MARKER in raw:
        print(
            f"ERROR: {path} declares lean_bridge_schema `{LEAN_BRIDGE_SCHEMA}`, "
            f"not lean_obligation_schema `{LEAN_OBLIGATION_SCHEMA}`; "
            "verify bridge modules with `python3 bridge/verify_bridge.py` instead",
            file=sys.stderr,
        )
        return 1

    if SCHEMA_MARKER not in raw:
        print(
            f"ERROR: missing lean_obligation_schema header `{SCHEMA_MARKER}` in {path}",
            file=sys.stderr,
        )
        return 1

    code = strip_comments(raw)
    if IMPORT_DECL_RE.search(code) or re.search(r"\bmeta\s+import\b", code):
        print(f"ERROR: emitted obligation {path} must not contain `import` statements", file=sys.stderr)
        return 1

    if AXIOM_DECL_RE.search(code):
        print(f"ERROR: custom `axiom` declaration forbidden in {path}", file=sys.stderr)
        return 1

    for kw in FORBIDDEN_KEYWORDS:
        if re.search(rf"\b{kw}\b", code):
            print(f"ERROR: forbidden `{kw}` in {path}", file=sys.stderr)
            return 1

    if FORBIDDEN_DIRECTIVES_RE.search(code):
        print(f"ERROR: forbidden `#eval` directive in {path}", file=sys.stderr)
        return 1

    declared_theorems = find_declared_theorems(code)

    proc = subprocess.run(
        ["lean", "-D", "warningAsError=true", str(path)],
        capture_output=True,
        text=True,
        check=False,
    )
    output = proc.stdout + proc.stderr
    if output:
        print(output, end="")
    if proc.returncode != 0:
        print(f"ERROR: `lean -D warningAsError=true {path}` failed", file=sys.stderr)
        return 1

    for bad_ax in sorted(DISALLOWED_AXIOMS):
        if bad_ax in output:
            print(f"ERROR: `{bad_ax}` detected in {path}", file=sys.stderr)
            return 1

    seen = 0
    printed_names: set[str] = set()
    for m in AXIOM_LINE.finditer(output):
        seen += 1
        name = m.group(1)
        printed_names.add(name)
        axioms_str = m.group(2)
        used = {a.strip() for a in axioms_str.split(",") if a.strip()} if axioms_str else set()
        extra = used - ALLOWED_AXIOMS
        if extra:
            print(f"ERROR: {name} uses disallowed axioms: {sorted(extra)}", file=sys.stderr)
            return 1

    if seen == 0:
        print(f"ERROR: no `#print axioms` audit output found in {path}", file=sys.stderr)
        return 1

    missing = [t for t in declared_theorems if not _theorem_covered(t, printed_names)]
    if missing:
        print(
            f"ERROR: missing `#print axioms` verification for theorem(s) in {path}: "
            f"{', '.join(missing)}",
            file=sys.stderr,
        )
        return 1

    print(
        f"verify_emitted_lean: OK ({path}; lean_obligation_schema={LEAN_OBLIGATION_SCHEMA}, "
        f"{seen} declaration(s) verified, zero external deps)"
    )
    return 0


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    return verify_file(Path(sys.argv[1]))


if __name__ == "__main__":
    raise SystemExit(main())
