#!/usr/bin/env python3
"""Kernel-axiom audit for a Lean file full of `#print axioms` commands.

Usage:
    python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice

Elaborates the audit file with `lake env lean`, parses every `#print axioms`
output line, and fails if any declaration depends on an axiom outside the
explicit whitelist (including `sorryAx`, `Lean.ofReduceBool`, or
`Lean.trustCompiler`), if zero declarations were parsed, or if Lean exits
non-zero.
"""

from __future__ import annotations

import re
import subprocess
import sys

LINE = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.DOTALL,
)


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    audit_file = sys.argv[1]
    allowed = {a.strip() for a in sys.argv[2].split(",") if a.strip()}

    proc = subprocess.run(
        ["lake", "env", "lean", audit_file],
        capture_output=True,
        text=True,
        check=False,
    )
    output = proc.stdout + proc.stderr
    print(output, end="")

    if proc.returncode != 0:
        print(f"\nERROR: `lake env lean {audit_file}` failed", file=sys.stderr)
        return 1

    if "sorryAx" in output:
        print("\nERROR: a declaration depends on sorryAx", file=sys.stderr)
        return 1

    seen = 0
    failed = False
    for m in LINE.finditer(output):
        seen += 1
        name = m.group(1)
        axioms = m.group(2)
        used = {a.strip() for a in axioms.split(",") if a.strip()} if axioms else set()
        extra = used - allowed
        if extra:
            print(f"ERROR: {name} depends on disallowed axioms: {sorted(extra)}", file=sys.stderr)
            failed = True

    if seen == 0:
        print("\nERROR: no `#print axioms` output was parsed", file=sys.stderr)
        return 1
    if failed:
        return 1

    print(f"\nOK: {seen} declarations checked; axioms within {{{', '.join(sorted(allowed))}}}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
