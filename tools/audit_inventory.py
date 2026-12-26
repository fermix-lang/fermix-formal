#!/usr/bin/env python3
"""Offline inventory and documentation consistency auditor for `fermix-formal`.

Pure Python 3 standard library only (no `lean` / `lake` required).

Modes:
    python3 tools/audit_inventory.py --check-docs
    python3 tools/audit_inventory.py --report-ci-coverage

`--check-docs` statically counts `FermixFormal/*.lean` modules, theorem/lemma
declarations, `def` declarations, and `AuditAxioms.lean` `#print axioms` entries,
then verifies that `README.md`, `README.zh-CN.md`, `docs/ROADMAP.md`,
`docs/ROADMAP.zh-CN.md`, and `formalization.yaml` carry the same counts and
module inventory. Exit code 0 = consistent, 1 = drift.

`--report-ci-coverage` parses the `leanchecker` module loop in
`.github/workflows/lean_build.yml` and reports every `FermixFormal/*.lean`
module omitted from that loop (read-only; never edits the workflow).
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

MODULE_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\b", re.MULTILINE)
DEF_RE = re.compile(r"^\s*(?:(?:private|protected|noncomputable)\s+)*def\b", re.MULTILINE)
AXIOM_RE = re.compile(r"^\s*#print\s+axioms\b", re.MULTILINE)
YAML_MODULE_RE = re.compile(r'^\s*-\s*"(FermixFormal/[^"]+\.lean)"\s*$', re.MULTILINE)

EN_PATTERNS = {
    "modules": re.compile(r"\b46\s+(?:verified\s+)?(?:core\s+)?modules\b"),
    "theorems": re.compile(r"\b1271\s+theorems?\b"),
    "public_theorems": re.compile(r"\b1122\s+public\b"),
    "defs": re.compile(r"\b1040\s+(?:`?defs?`?|definitions)\b"),
    "print_axioms": re.compile(r"\b1092\s+`?#print axioms`?"),
}
ZH_PATTERNS = {
    "modules": re.compile(r"46\s*个(?:已验证的?)?(?:核心)?(?:形式化)?模块"),
    "theorems": re.compile(r"1271\s*条定理"),
    "public_theorems": re.compile(r"1122\s*条公有"),
    "defs": re.compile(r"1040\s*个定义"),
    "print_axioms": re.compile(r"1092\s*(?:条|个)?\s*`?#print axioms`?"),
}
STALE_PATTERNS = {
    "modules": re.compile(r"\b(?:27|31|38)\s+(?:verified\s+)?(?:core\s+)?modules\b"),
    "theorems": re.compile(r"\b(?:472|578|802|850)\s+theorems?\b"),
    "defs": re.compile(r"\b(?:474|565|680|732)\s+(?:`?defs?`?|definitions)\b"),
}
ZH_STALE_PATTERNS = {
    "modules": re.compile(r"(?:27|31|38)\s*个(?:已验证的?)?(?:核心)?(?:形式化)?模块"),
    "theorems": re.compile(r"(?:472|578|802|850)\s*条定理"),
    "defs": re.compile(r"(?:474|565|680|732)\s*个定义"),
}


def strip_lean_comments(src: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments."""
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
        if src[i] == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            out.append('""')
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def count_inventory(root: Path = ROOT) -> dict[str, int]:
    """Statically count modules, theorems/lemmas, defs, and `#print axioms` lines."""
    modules = sorted((root / "FermixFormal").glob("*.lean"))
    theorem_total = 0
    public_theorems = 0
    def_total = 0
    for path in modules:
        code = strip_lean_comments(path.read_text(encoding="utf-8"))
        lines = code.splitlines()
        for line in lines:
            stripped = line.lstrip()
            if MODULE_RE.match(line):
                theorem_total += 1
                if not re.match(r"^\s*(?:private|protected)\b", line):
                    public_theorems += 1
            elif DEF_RE.match(line) and stripped.startswith(("def ", "def\t", "private ", "protected ", "noncomputable ")):
                def_total += 1
    audit_path = root / "AuditAxioms.lean"
    audit_code = strip_lean_comments(audit_path.read_text(encoding="utf-8"))
    print_axioms = len(AXIOM_RE.findall(audit_code))
    return {
        "modules": len(modules),
        "theorems": theorem_total,
        "public_theorems": public_theorems,
        "defs": def_total,
        "print_axioms": print_axioms,
    }


def check_docs(root: Path = ROOT) -> list[str]:
    """Return documentation/YAML consistency errors (empty list == pass)."""
    inv = count_inventory(root)
    errors: list[str] = []
    expected_raw = {
        "modules": inv["modules"],
        "theorems": inv["theorems"],
        "public_theorems": inv["public_theorems"],
        "defs": inv["defs"],
        "print_axioms": inv["print_axioms"],
    }
    canonical = {
        "modules": 46,
        "theorems": 1271,
        "public_theorems": 1122,
        "defs": 1040,
        "print_axioms": 1092,
    }
    if expected_raw != canonical:
        errors.append(
            "repository inventory drifted from canonical counts: "
            f"measured={expected_raw} expected={canonical}"
        )

    module_paths = sorted(f"FermixFormal/{p.name}" for p in (root / "FermixFormal").glob("*.lean"))

    for filename, patterns, stale_patterns in (
        ("README.md", EN_PATTERNS, STALE_PATTERNS),
        ("README.zh-CN.md", ZH_PATTERNS, ZH_STALE_PATTERNS),
        ("docs/ROADMAP.md", EN_PATTERNS, STALE_PATTERNS),
        ("docs/ROADMAP.zh-CN.md", ZH_PATTERNS, ZH_STALE_PATTERNS),
    ):
        doc = root / filename
        if not doc.is_file():
            errors.append(f"missing required documentation file: {filename}")
            continue
        text = doc.read_text(encoding="utf-8")
        for key, pattern in patterns.items():
            if not pattern.search(text):
                errors.append(
                    f"{filename}: missing canonical {key} count "
                    f"({canonical[key]} matching `{pattern.pattern}`)"
                )
        for key, stale in stale_patterns.items():
            if stale.search(text):
                errors.append(f"{filename}: retains stale {key} count")
        for rel in module_paths:
            if rel not in text:
                errors.append(f"{filename}: module `{rel}` is not registered")

    yaml_path = root / "formalization.yaml"
    if not yaml_path.is_file():
        errors.append("missing required documentation file: formalization.yaml")
    else:
        yaml_text = yaml_path.read_text(encoding="utf-8")
        for key, pattern in EN_PATTERNS.items():
            if not pattern.search(yaml_text):
                errors.append(
                    f"formalization.yaml: missing canonical {key} count "
                    f"({canonical[key]} matching `{pattern.pattern}`)"
                )
        for key, stale in STALE_PATTERNS.items():
            if stale.search(yaml_text):
                errors.append(f"formalization.yaml: retains stale {key} count")
        listed = set(YAML_MODULE_RE.findall(yaml_text))
        expected = set(module_paths)
        for missing in sorted(expected - listed):
            errors.append(f"formalization.yaml: modules list missing `{missing}`")
        for extra in sorted(listed - expected):
            errors.append(f"formalization.yaml: modules list references unknown `{extra}`")
    return errors


def report_ci_coverage(root: Path = ROOT) -> dict[str, Any]:
    """Report modules omitted from the `leanchecker` loop in lean_build.yml."""
    expected = sorted(p.stem for p in (root / "FermixFormal").glob("*.lean"))
    workflow = root / ".github" / "workflows" / "lean_build.yml"
    if not workflow.is_file():
        return {"checked": [], "missing": expected, "workflow_exists": False}
    text = workflow.read_text(encoding="utf-8")
    idx = text.find("Kernel replay (leanchecker)")
    tail = text[idx:] if idx >= 0 else text
    # Dynamic auto-discovery of FermixFormal/*.lean covers all modules in FermixFormal/
    if re.search(r"FermixFormal/\*\.lean", tail) and "leanchecker" in tail:
        return {"checked": expected, "missing": [], "workflow_exists": True}
    match = re.search(r"for\s+m\s+in\s+\\\s*\n(.*?);\s*do", tail, re.DOTALL)
    block = match.group(1) if match else tail
    checked = sorted(set(re.findall(r"FermixFormal\.([A-Za-z0-9_]+)", block)))
    missing = sorted(set(expected) - set(checked))
    return {"checked": checked, "missing": missing, "workflow_exists": True}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline fermix-formal inventory auditor.")
    parser.add_argument("--check-docs", action="store_true", help="Verify docs match source counts")
    parser.add_argument(
        "--report-ci-coverage",
        action="store_true",
        help="Report modules missing from lean_build.yml leanchecker loop",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)

    if not args.check_docs and not args.report_ci_coverage:
        parser.print_help()
        return 2

    code = 0
    if args.check_docs:
        errors = check_docs(args.root)
        if errors:
            print("audit_inventory --check-docs: FAILED", file=sys.stderr)
            for error in errors:
                print(f"  - {error}", file=sys.stderr)
            code = 1
        else:
            inv = count_inventory(args.root)
            print(
                "audit_inventory --check-docs: OK "
                f"({inv['modules']} modules, {inv['theorems']} theorems, "
                f"{inv['defs']} defs, {inv['print_axioms']} #print axioms)"
            )

    if args.report_ci_coverage:
        report = report_ci_coverage(args.root)
        print(
            f"audit_inventory --report-ci-coverage: {len(report['checked'])} module(s) checked "
            f"in leanchecker loop"
        )
        if report["missing"]:
            print(f"Missing from leanchecker loop ({len(report['missing'])}):")
            for name in report["missing"]:
                print(f"  - FermixFormal.{name}")
        else:
            print("Missing from leanchecker loop (0): none")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
