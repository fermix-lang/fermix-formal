#!/usr/bin/env python3
"""Mechanical anti-drift gate between Fermix Stage-1 IR and fermix-formal Lean 4 proofs.

Validates two boundaries:
1. Optional Stage-1 source <-> snapshot sync (`--fermix-root <dir>`): parses live
   `bootstrap/stage1/src/fcore_v2.fmx` and `bootstrap/stage1/src/hir_cfg.fmx` and
   verifies every tracked constant table (`FC2_PRIM_*`, `HIR_STMT_*`, `CFG_TERM_*`,
   `CFG_EDGE_*`) and read-only view struct (`Fc2*View`, `Hir*View`) matches
   `scripts/ir_contract_snapshot.json` 1:1.
2. Snapshot <-> Lean 4 formalization sync (always runs): parses `FermixFormal/*.lean`
   and rejects any tag-code swap, phantom/missing variant, or view-struct field drift.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SNAPSHOT = ROOT / "scripts" / "ir_contract_snapshot.json"

_CONST_RE = re.compile(r"^\s*(?:pub\s+)?const\s+([A-Z0-9_]+)\s*:\s*i64\s*=\s*(-?\d+)\s*;", re.MULTILINE)
_FMX_STRUCT_RE = re.compile(r"(?:pub\s+)?struct\s+([A-Za-z0-9_]+)\s*\{([^}]*)\}", re.DOTALL)
_FMX_FIELD_RE = re.compile(r"^\s*(?:pub\s+)?([a-zA-Z_][a-zA-Z0-9_]*)\s*:", re.MULTILINE)

_LEAN_STRUCT_RE = re.compile(
    r"structure\s+([A-Za-z0-9_]+)\s+where\b(.*?)(?=\n(?:deriving\b|structure\b|inductive\b|def\b|theorem\b|lemma\b|private\b|end\b|--\s*=|/-!)|\Z)",
    re.DOTALL,
)
_LEAN_FIELD_RE = re.compile(r"^\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*:", re.MULTILINE)

# Canonical alias maps for Lean constructor names -> Stage-1 constant suffix
_CFG_TERM_ALIASES = {
    "jump": "JUMP",
    "branch": "BRANCH",
    "switch": "SWITCH",
    "ret": "RETURN",
    "return": "RETURN",
    "brk": "BREAK",
    "break": "BREAK",
    "cont": "CONTINUE",
    "continue": "CONTINUE",
    "unreachable": "UNREACHABLE",
}

_CFG_EDGE_ALIASES = {
    "fallthrough": "FALLTHROUGH",
    "trueedge": "TRUE",
    "true": "TRUE",
    "falseedge": "FALSE",
    "false": "FALSE",
    "switcharm": "SWITCH_ARM",
    "back": "BACK",
    "brk": "BREAK",
    "break": "BREAK",
    "cont": "CONTINUE",
    "continue": "CONTINUE",
}


def _strip_fmx_comments(text: str) -> str:
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())


def _strip_lean_line_comments(text: str) -> str:
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def extract_fmx_constants(text: str, prefix: str) -> dict[str, int]:
    """Extract `const PREFIX_NAME: i64 = N;` entries from a `.fmx` file."""
    clean = _strip_fmx_comments(text)
    out: dict[str, int] = {}
    full_prefix = f"{prefix}_"
    for name, val in _CONST_RE.findall(clean):
        if name.startswith(full_prefix):
            out[name[len(full_prefix) :]] = int(val)
    return out


def extract_fmx_struct_fields(text: str) -> dict[str, list[str]]:
    """Extract `{struct_name: [field_names...]}` from a `.fmx` file."""
    clean = _strip_fmx_comments(text)
    out: dict[str, list[str]] = {}
    for sname, body in _FMX_STRUCT_RE.findall(clean):
        out[sname] = _FMX_FIELD_RE.findall(body)
    return out


def extract_lean_struct_fields(text: str) -> dict[str, list[str]]:
    """Extract `{structure_name: [field_names...]}` from a `.lean` file."""
    clean = _strip_lean_line_comments(text)
    out: dict[str, list[str]] = {}
    for sname, body in _LEAN_STRUCT_RE.findall(clean):
        fields: list[str] = []
        for line in body.splitlines():
            stripped = line.strip()
            if stripped.startswith("deriving "):
                break
            m = _LEAN_FIELD_RE.match(line)
            if m:
                fields.append(m.group(1))
        out[sname] = fields
    return out


def extract_lean_to_code_map(text: str, fn_header: str) -> dict[str, int]:
    """Parse `def <fn_header> ... | .ctor => N` match arms."""
    m = re.search(rf"def\s+{re.escape(fn_header)}\b.*?(?=\n(?:def\s|theorem\s|lemma\s|structure\s|inductive\s|/--|/-!)|\Z)", text, re.DOTALL)
    if not m:
        return {}
    block = _strip_lean_line_comments(m.group(0))
    out: dict[str, int] = {}
    for ctor, val in re.findall(r"\|\s*\.([a-zA-Z0-9_]+)\s*=>\s*(-?\d+)", block):
        out[ctor.upper()] = int(val)
    return out


def extract_lean_tag_classifier_map(
    text: str, fn_name: str, aliases: dict[str, str]
) -> dict[str, int]:
    """Parse `def <fn_name> ... | N => .ctor` match arms into `{CANON_NAME: N}`."""
    m = re.search(rf"def\s+{re.escape(fn_name)}\b.*?(?=\n(?:def\s|theorem\s|lemma\s|structure\s|inductive\s|/--|/-!)|\Z)", text, re.DOTALL)
    if not m:
        return {}
    block = _strip_lean_line_comments(m.group(0))
    out: dict[str, int] = {}
    for val, ctor in re.findall(r"\|\s*(-?\d+)\s*=>\s*\.([a-zA-Z0-9_]+)", block):
        key = aliases.get(ctor.lower(), ctor.upper())
        out[key] = int(val)
    return out


def check_stage1_against_snapshot(fermix_root: Path, snapshot: dict) -> list[str]:
    """Verify Stage-1 `.fmx` files match `ir_contract_snapshot.json` 1:1."""
    errors: list[str] = []
    fc2_path = fermix_root / snapshot["source_files"]["fcore_v2"]
    hir_path = fermix_root / snapshot["source_files"]["hir_cfg"]
    if not fc2_path.is_file():
        return [f"missing Stage-1 source: {fc2_path}"]
    if not hir_path.is_file():
        return [f"missing Stage-1 source: {hir_path}"]

    fc2_text = fc2_path.read_text(encoding="utf-8")
    hir_text = hir_path.read_text(encoding="utf-8")

    stage1_consts = {
        "FC2_PRIM": extract_fmx_constants(fc2_text, "FC2_PRIM"),
        "HIR_STMT": extract_fmx_constants(hir_text, "HIR_STMT"),
        "CFG_TERM": extract_fmx_constants(hir_text, "CFG_TERM"),
        "CFG_EDGE": extract_fmx_constants(hir_text, "CFG_EDGE"),
    }
    for group, expected in snapshot["constants"].items():
        actual = stage1_consts.get(group, {})
        if actual != expected:
            errors.append(
                f"Stage-1 {group} constants drifted from snapshot: "
                f"stage1={actual} != snapshot={expected}"
            )

    stage1_structs = {}
    stage1_structs.update(extract_fmx_struct_fields(fc2_text))
    stage1_structs.update(extract_fmx_struct_fields(hir_text))
    for vname, expected_fields in snapshot["views"].items():
        actual_fields = stage1_structs.get(vname)
        if actual_fields is None:
            errors.append(f"Stage-1 missing view struct {vname}")
        elif actual_fields != expected_fields:
            errors.append(
                f"Stage-1 view struct {vname} fields drifted from snapshot: "
                f"stage1={actual_fields} != snapshot={expected_fields}"
            )
    return errors


def check_lean_against_snapshot(formal_root: Path, snapshot: dict) -> list[str]:
    """Verify Lean 4 formalization files match `ir_contract_snapshot.json` 1:1."""
    errors: list[str] = []
    expected_prim = snapshot["constants"]["FC2_PRIM"]

    # 1. AbiClassifier.lean: CanonicalPrimTag.toCode must match FC2_PRIM 0..16 1:1
    abi_path = formal_root / "FermixFormal" / "AbiClassifier.lean"
    if abi_path.is_file():
        abi_text = abi_path.read_text(encoding="utf-8")
        if "inductive CanonicalPrimTag" in abi_text:
            actual_prim = extract_lean_to_code_map(abi_text, "toCode")
            if not actual_prim:
                actual_prim = extract_lean_to_code_map(abi_text, "CanonicalPrimTag.toCode")
            if actual_prim != expected_prim:
                errors.append(
                    f"AbiClassifier.lean CanonicalPrimTag.toCode drifted from FC2_PRIM: "
                    f"lean={actual_prim} != expected={expected_prim}"
                )

    # 2. CoreIrLowering.lean: Fc2TypeView / Fc2FnView / Fc2ExprView fields (when present)
    cil_path = formal_root / "FermixFormal" / "CoreIrLowering.lean"
    if cil_path.is_file():
        cil_structs = extract_lean_struct_fields(cil_path.read_text(encoding="utf-8"))
        for vname in ("Fc2TypeView", "Fc2FnView", "Fc2ExprView"):
            if vname in cil_structs:
                expected_fields = snapshot["views"][vname]
                if cil_structs[vname] != expected_fields:
                    errors.append(
                        f"CoreIrLowering.lean {vname} fields drifted from Stage-1: "
                        f"lean={cil_structs[vname]} != expected={expected_fields}"
                    )

    # 3. VerifiedLowering.lean: Hir*View fields and CFG_TERM / CFG_EDGE tag maps (when present)
    vl_path = formal_root / "FermixFormal" / "VerifiedLowering.lean"
    if vl_path.is_file():
        vl_text = vl_path.read_text(encoding="utf-8")
        vl_structs = extract_lean_struct_fields(vl_text)
        for vname in ("HirStmtView", "HirBbSealView", "HirEdgeView"):
            if vname in vl_structs:
                expected_fields = snapshot["views"][vname]
                if vl_structs[vname] != expected_fields:
                    errors.append(
                        f"VerifiedLowering.lean {vname} fields drifted from Stage-1: "
                        f"lean={vl_structs[vname]} != expected={expected_fields}"
                    )
        if "def classifyCfgTermTag" in vl_text or "def classifyHirTermTag" in vl_text:
            fn = "classifyCfgTermTag" if "def classifyCfgTermTag" in vl_text else "classifyHirTermTag"
            actual_term = extract_lean_tag_classifier_map(vl_text, fn, _CFG_TERM_ALIASES)
            expected_term = snapshot["constants"]["CFG_TERM"]
            if actual_term != expected_term:
                errors.append(
                    f"VerifiedLowering.lean {fn} drifted from CFG_TERM: "
                    f"lean={actual_term} != expected={expected_term}"
                )
        if "def classifyCfgEdgeTag" in vl_text:
            actual_edge = extract_lean_tag_classifier_map(
                vl_text, "classifyCfgEdgeTag", _CFG_EDGE_ALIASES
            )
            expected_edge = snapshot["constants"]["CFG_EDGE"]
            if actual_edge != expected_edge:
                errors.append(
                    f"VerifiedLowering.lean classifyCfgEdgeTag drifted from CFG_EDGE: "
                    f"lean={actual_edge} != expected={expected_edge}"
                )

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--formal-root",
        type=Path,
        default=ROOT,
        help="Path to fermix-formal repository root.",
    )
    parser.add_argument(
        "--snapshot",
        type=Path,
        default=DEFAULT_SNAPSHOT,
        help="Path to ir_contract_snapshot.json.",
    )
    parser.add_argument(
        "--fermix-root",
        type=Path,
        default=None,
        help="Optional path to fermix repository root for live Stage-1 cross-repo verification.",
    )
    args = parser.parse_args(argv)

    snapshot = json.loads(args.snapshot.read_text(encoding="utf-8"))
    errors: list[str] = []
    if args.fermix_root is not None:
        errors.extend(check_stage1_against_snapshot(args.fermix_root, snapshot))
    errors.extend(check_lean_against_snapshot(args.formal_root, snapshot))

    if errors:
        print("verify_ir_contract_sync: FAILED", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    mode = "cross-repo+lean" if args.fermix_root is not None else "snapshot+lean"
    print(f"verify_ir_contract_sync: OK ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
