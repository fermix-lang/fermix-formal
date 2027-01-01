#!/usr/bin/env python3
"""Mechanical anti-drift gate between Fermix Stage-1 IR and fermix-formal Lean 4 proofs.

Validates three boundaries:
1. Tiered snapshot schema integrity (always runs): rejects legacy flat `"views"` maps,
   requires `lean_proved_views` to exactly match the views verified by Lean 4 checks,
   requires every `stage1_structural_views` entry to explicitly declare
   `"lean_verified": false`, forbids tier overlap, and requires `oob_sentinels` to align
   1:1 with the union of Tier 1 and Tier 2 views.
2. Optional Stage-1 source <-> snapshot sync (`--fermix-root <dir>`): parses live
   `bootstrap/stage1/src/fcore_v2.fmx`, `bootstrap/stage1/src/hir_cfg.fmx`, and
   `bootstrap/stage1/src/abi_ir.fmx` and verifies every tracked constant table
   (`FC2_PRIM_*`, `ABI_PRIM_*`, `HIR_STMT_*`, `CFG_TERM_*`, `CFG_EDGE_*`), read-only
   view struct across both tiers (`Fc2*View`, `Hir*View`, `Abi*View`), and fail-closed
   OOB sentinel literal matches `scripts/ir_contract_snapshot.json` 1:1.
3. Snapshot <-> Lean 4 formalization sync (always runs): parses `FermixFormal/*.lean`
   and strictly requires every tracked tag classifier, Tier 1 (`lean_proved_views`)
   view struct, and OOB sentinel to exist and match the snapshot 1:1 (rejecting tag
   swaps, phantom/missing variants, field drift, sentinel drift, or silently deleted
   definitions).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_SNAPSHOT = ROOT / "scripts" / "ir_contract_snapshot.json"

_CONST_RE = re.compile(
    r"^\s*(?:pub\s+)?const\s+([A-Z0-9_]+)\s*:\s*i64\s*=\s*(-?\d+)\s*;", re.MULTILINE
)
_FMX_STRUCT_RE = re.compile(r"(?:pub\s+)?struct\s+([A-Za-z0-9_]+)\s*\{([^}]*)\}", re.DOTALL)
_FMX_FIELD_RE = re.compile(r"^\s*(?:pub\s+)?([a-zA-Z_][a-zA-Z0-9_]*)\s*:", re.MULTILINE)
_FMX_LIT_FIELD_RE = re.compile(r"([a-zA-Z_][a-zA-Z0-9_]*)\s*:\s*([^,\n}]+)")

_LEAN_STRUCT_RE = re.compile(
    r"structure\s+([A-Za-z0-9_]+)\s+where\b(.*?)(?=\n(?:deriving\b|structure\b|inductive\b|def\b|theorem\b|lemma\b|private\b|end\b|--\s*=|/-!)|\Z)",
    re.DOTALL,
)
_LEAN_FIELD_RE = re.compile(r"^\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*:", re.MULTILINE)
_LEAN_ASSIGN_RE = re.compile(r"([a-zA-Z_][a-zA-Z0-9_]*)\s*:=\s*(true|false|-?\d+)")

# Canonical alias maps for Lean constructor names -> Stage-1 constant suffix
_HIR_STMT_ALIASES = {
    "decl": "DECL",
    "assign": "ASSIGN",
    "expr": "EXPR",
    "buffill": "BUF_FILL",
    "bufwrite": "BUF_WRITE",
    "cond": "COND",
    "ret": "RETURN",
    "return": "RETURN",
}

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

_FC2_LEAN_OOB_DEFS = {
    "Fc2TypeView": "invalidTypeView",
    "Fc2FnView": "invalidFnView",
    "Fc2ExprView": "invalidExprView",
    "Fc2FnParamView": "fc2FnParamViewOob",
    "Fc2LayoutView": "fc2LayoutViewOob",
}

_HIR_LEAN_OOB_DEFS = {
    "HirStmtView": "projectHirStmtView",
    "HirBbSealView": "projectHirBbSealView",
    "HirEdgeView": "projectHirEdgeView",
    "HirSymView": "projectHirSymView",
}

_ABI_LEAN_OOB_DEFS = {
    "AbiDeclView": "abiDeclViewOob",
    "AbiFnView": "abiFnViewOob",
    "AbiParamView": "abiParamViewOob",
    "AbiStructView": "abiStructViewOob",
    "AbiEnumView": "abiEnumViewOob",
}


def _strip_fmx_comments(text: str) -> str:
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())


def _strip_lean_line_comments(text: str) -> str:
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def _parse_sentinel_scalar(raw: str) -> bool | int | str:
    val = raw.strip().rstrip(",").strip()
    if val == "false":
        return False
    if val == "true":
        return True
    if re.fullmatch(r"-?\d+", val):
        return int(val)
    if re.fullmatch(r"[a-zA-Z0-9_]+_id_none\(\)", val):
        return -1
    return val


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


def extract_fmx_oob_sentinel(text: str, struct_name: str) -> dict[str, bool | int | str] | None:
    """Extract the `return <struct_name>.{ valid: false, ... };` OOB sentinel literal."""
    clean = _strip_fmx_comments(text)
    pat = re.compile(rf"return\s+{re.escape(struct_name)}\.\{{([^}}]*)\}}", re.DOTALL)
    for m in pat.finditer(clean):
        fields: dict[str, bool | int | str] = {}
        for fname, raw_val in _FMX_LIT_FIELD_RE.findall(m.group(1)):
            fields[fname] = _parse_sentinel_scalar(raw_val)
        if fields.get("valid") is False:
            return fields
    return None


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


def _extract_lean_def_block(text: str, def_name: str) -> str | None:
    m = re.search(
        rf"def\s+{re.escape(def_name)}\b.*?(?=\n(?:def\s|theorem\s|lemma\s|structure\s|inductive\s|/--|/-!)|\Z)",
        text,
        re.DOTALL,
    )
    return _strip_lean_line_comments(m.group(0)) if m else None


def extract_lean_oob_sentinel(
    text: str, def_name: str, *, after_none_arm: bool = False
) -> dict[str, bool | int] | None:
    """Extract a `{ valid := false, ... }` OOB sentinel struct literal from a Lean `def`."""
    block = _extract_lean_def_block(text, def_name)
    if block is None:
        return None
    region = block
    if after_none_arm:
        none_m = re.search(r"\|\s*none\s*=>\s*(.*)", block, re.DOTALL)
        if not none_m:
            return None
        region = none_m.group(1)
    brace_m = re.search(r"\{([^}]*)\}", region, re.DOTALL)
    if not brace_m:
        return None
    fields: dict[str, bool | int] = {}
    for fname, raw_val in _LEAN_ASSIGN_RE.findall(brace_m.group(1)):
        if raw_val == "false":
            fields[fname] = False
        elif raw_val == "true":
            fields[fname] = True
        else:
            fields[fname] = int(raw_val)
    return fields if fields.get("valid") is False else None


def extract_lean_to_code_map(text: str, fn_header: str) -> dict[str, int]:
    """Parse `def <fn_header> ... | .ctor => N` match arms."""
    block = _extract_lean_def_block(text, fn_header)
    if block is None:
        return {}
    out: dict[str, int] = {}
    for ctor, val in re.findall(r"\|\s*\.([a-zA-Z0-9_]+)\s*=>\s*(-?\d+)", block):
        out[ctor.upper()] = int(val)
    return out


def extract_lean_tag_classifier_map(
    text: str, fn_name: str, aliases: dict[str, str]
) -> dict[str, int]:
    """Parse `def <fn_name> ... | N => .ctor` match arms into `{CANON_NAME: N}`."""
    block = _extract_lean_def_block(text, fn_name)
    if block is None:
        return {}
    out: dict[str, int] = {}
    for val, ctor in re.findall(r"\|\s*(-?\d+)\s*=>\s*\.([a-zA-Z0-9_]+)", block):
        key = aliases.get(ctor.lower(), ctor.upper())
        out[key] = int(val)
    return out


def validate_snapshot_schema(snapshot: dict) -> list[str]:
    """Fail-closed validation of the 2-tier snapshot schema."""
    errors: list[str] = []
    if "views" in snapshot:
        errors.append(
            "legacy flat 'views' map is forbidden; use 'lean_proved_views' and 'stage1_structural_views'"
        )

    lean_views = snapshot.get("lean_proved_views")
    if not isinstance(lean_views, dict):
        errors.append("snapshot missing required dict 'lean_proved_views'")
        lean_views = {}

    stage1_views = snapshot.get("stage1_structural_views")
    if not isinstance(stage1_views, dict):
        errors.append("snapshot missing required dict 'stage1_structural_views'")
        stage1_views = {}

    expected_lean_set = (
        set(_FC2_LEAN_OOB_DEFS.keys())
        | set(_HIR_LEAN_OOB_DEFS.keys())
        | set(_ABI_LEAN_OOB_DEFS.keys())
    )
    actual_lean_set = set(lean_views.keys())
    unproved_in_tier1 = sorted(actual_lean_set - expected_lean_set)
    if unproved_in_tier1:
        errors.append(
            f"lean_proved_views contains view(s) without Lean 4 checks: {unproved_in_tier1}"
        )
    missing_from_tier1 = sorted(expected_lean_set - actual_lean_set)
    if missing_from_tier1:
        errors.append(
            f"lean_proved_views missing required Lean-checked view(s): {missing_from_tier1}"
        )

    for vname, fields in lean_views.items():
        if not isinstance(fields, list) or not all(isinstance(f, str) for f in fields) or not fields:
            errors.append(f"lean_proved_views.{vname} must be a non-empty list of field names")

    overlap = sorted(actual_lean_set & set(stage1_views.keys()))
    if overlap:
        errors.append(f"view(s) listed in both lean_proved_views and stage1_structural_views: {overlap}")

    for vname, meta in stage1_views.items():
        if not isinstance(meta, dict):
            errors.append(
                f"stage1_structural_views.{vname} must be an object with 'lean_verified': false and 'fields'"
            )
            continue
        if meta.get("lean_verified") is not False:
            errors.append(
                f"stage1_structural_views.{vname} must explicitly set 'lean_verified': false (got {meta.get('lean_verified')!r})"
            )
        fields = meta.get("fields")
        if not isinstance(fields, list) or not all(isinstance(f, str) for f in fields) or not fields:
            errors.append(
                f"stage1_structural_views.{vname}.fields must be a non-empty list of field names"
            )

    all_views = actual_lean_set | set(stage1_views.keys())
    oob_sentinels = snapshot.get("oob_sentinels")
    if not isinstance(oob_sentinels, dict):
        errors.append("snapshot missing required dict 'oob_sentinels'")
    else:
        oob_keys = set(oob_sentinels.keys())
        extra_oob = sorted(oob_keys - all_views)
        missing_oob = sorted(all_views - oob_keys)
        if extra_oob:
            errors.append(f"oob_sentinels contains view(s) not in tiered schema: {extra_oob}")
        if missing_oob:
            errors.append(f"oob_sentinels missing sentinel(s) for tiered view(s): {missing_oob}")

    return errors


def _iter_all_tiered_views(snapshot: dict) -> list[tuple[str, list[str], str]]:
    """Yield `(view_name, fields, tier_label)` across Tier 1 and Tier 2."""
    out: list[tuple[str, list[str], str]] = []
    for vname, fields in snapshot.get("lean_proved_views", {}).items():
        if isinstance(fields, list):
            out.append((vname, fields, "lean-proved"))
    for vname, meta in snapshot.get("stage1_structural_views", {}).items():
        if isinstance(meta, dict) and isinstance(meta.get("fields"), list):
            out.append((vname, meta["fields"], "stage1-structural (unproved)"))
    return out


def check_stage1_against_snapshot(fermix_root: Path, snapshot: dict) -> list[str]:
    """Verify Stage-1 `.fmx` files match `ir_contract_snapshot.json` 1:1."""
    errors = validate_snapshot_schema(snapshot)
    fc2_path = fermix_root / snapshot["source_files"]["fcore_v2"]
    hir_path = fermix_root / snapshot["source_files"]["hir_cfg"]
    abi_path = fermix_root / snapshot["source_files"]["abi_ir"]
    for p in (fc2_path, hir_path, abi_path):
        if not p.is_file():
            return errors + [f"missing Stage-1 source: {p}"]

    fc2_text = fc2_path.read_text(encoding="utf-8")
    hir_text = hir_path.read_text(encoding="utf-8")
    abi_text = abi_path.read_text(encoding="utf-8")

    stage1_consts = {
        "FC2_PRIM": extract_fmx_constants(fc2_text, "FC2_PRIM"),
        "ABI_PRIM": extract_fmx_constants(abi_text, "ABI_PRIM"),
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

    if stage1_consts["ABI_PRIM"] != stage1_consts["FC2_PRIM"]:
        errors.append(
            "Stage-1 ABI_PRIM diverged from FC2_PRIM SSOT: "
            f"abi={stage1_consts['ABI_PRIM']} != fc2={stage1_consts['FC2_PRIM']}"
        )

    stage1_structs: dict[str, list[str]] = {}
    stage1_structs.update(extract_fmx_struct_fields(fc2_text))
    stage1_structs.update(extract_fmx_struct_fields(hir_text))
    stage1_structs.update(extract_fmx_struct_fields(abi_text))
    for vname, expected_fields, tier in _iter_all_tiered_views(snapshot):
        actual_fields = stage1_structs.get(vname)
        if actual_fields is None:
            errors.append(f"Stage-1 missing view struct {vname} [{tier}]")
        elif actual_fields != expected_fields:
            errors.append(
                f"Stage-1 view struct {vname} [{tier}] fields drifted from snapshot: "
                f"stage1={actual_fields} != snapshot={expected_fields}"
            )

    for vname, expected_oob in snapshot.get("oob_sentinels", {}).items():
        if vname.startswith("Fc2"):
            src_text = fc2_text
        elif vname.startswith("Abi"):
            src_text = abi_text
        else:
            src_text = hir_text
        actual_oob = extract_fmx_oob_sentinel(src_text, vname)
        if actual_oob is None:
            errors.append(f"Stage-1 missing OOB sentinel literal for {vname}")
        elif actual_oob != expected_oob:
            errors.append(
                f"Stage-1 {vname} OOB sentinel drifted from snapshot: "
                f"stage1={actual_oob} != snapshot={expected_oob}"
            )

    return errors


def check_lean_against_snapshot(formal_root: Path, snapshot: dict) -> list[str]:
    """Verify Lean 4 formalization files strictly contain and match `lean_proved_views` 1:1."""
    errors = validate_snapshot_schema(snapshot)
    lean_views = snapshot.get("lean_proved_views", {})
    if not isinstance(lean_views, dict):
        return errors
    expected_prim = snapshot["constants"]["FC2_PRIM"]
    expected_oob_map = snapshot.get("oob_sentinels", {})

    # 1. AbiClassifier.lean: CanonicalPrimTag.toCode must exist and match FC2_PRIM / ABI_PRIM 0..16 1:1
    abi_path = formal_root / "FermixFormal" / "AbiClassifier.lean"
    if not abi_path.is_file():
        errors.append("missing Lean module: FermixFormal/AbiClassifier.lean")
    else:
        abi_text = abi_path.read_text(encoding="utf-8")
        actual_prim = extract_lean_to_code_map(abi_text, "toCode")
        if not actual_prim:
            actual_prim = extract_lean_to_code_map(abi_text, "CanonicalPrimTag.toCode")
        if actual_prim != expected_prim:
            errors.append(
                f"AbiClassifier.lean CanonicalPrimTag.toCode drifted from FC2_PRIM: "
                f"lean={actual_prim} != expected={expected_prim}"
            )
        if "ABI_PRIM" in snapshot["constants"] and snapshot["constants"]["ABI_PRIM"] != expected_prim:
            errors.append("snapshot ABI_PRIM diverged from snapshot FC2_PRIM")

        abi_structs = extract_lean_struct_fields(abi_text)
        for vname, oob_def in _ABI_LEAN_OOB_DEFS.items():
            if vname not in lean_views:
                continue
            expected_fields = lean_views[vname]
            if vname not in abi_structs:
                errors.append(f"AbiClassifier.lean missing required view structure {vname}")
            elif abi_structs[vname] != expected_fields:
                errors.append(
                    f"AbiClassifier.lean {vname} fields drifted from Stage-1: "
                    f"lean={abi_structs[vname]} != expected={expected_fields}"
                )
            if vname in expected_oob_map:
                actual_oob = extract_lean_oob_sentinel(abi_text, oob_def)
                if actual_oob is None:
                    errors.append(
                        f"AbiClassifier.lean missing required OOB sentinel def {oob_def}"
                    )
                elif actual_oob != expected_oob_map[vname]:
                    errors.append(
                        f"AbiClassifier.lean {oob_def} OOB sentinel drifted from Stage-1: "
                        f"lean={actual_oob} != expected={expected_oob_map[vname]}"
                    )

    # 2. CoreIrLowering.lean: Fc2TypeView / Fc2FnView / Fc2ExprView fields + OOB sentinels
    cil_path = formal_root / "FermixFormal" / "CoreIrLowering.lean"
    if not cil_path.is_file():
        errors.append("missing Lean module: FermixFormal/CoreIrLowering.lean")
    else:
        cil_text = cil_path.read_text(encoding="utf-8")
        cil_structs = extract_lean_struct_fields(cil_text)
        for vname, oob_def in _FC2_LEAN_OOB_DEFS.items():
            if vname not in lean_views:
                continue
            expected_fields = lean_views[vname]
            if vname not in cil_structs:
                errors.append(f"CoreIrLowering.lean missing required view structure {vname}")
            elif cil_structs[vname] != expected_fields:
                errors.append(
                    f"CoreIrLowering.lean {vname} fields drifted from Stage-1: "
                    f"lean={cil_structs[vname]} != expected={expected_fields}"
                )
            if vname in expected_oob_map:
                actual_oob = extract_lean_oob_sentinel(cil_text, oob_def)
                if actual_oob is None:
                    errors.append(
                        f"CoreIrLowering.lean missing required OOB sentinel def {oob_def}"
                    )
                elif actual_oob != expected_oob_map[vname]:
                    errors.append(
                        f"CoreIrLowering.lean {oob_def} OOB sentinel drifted from Stage-1: "
                        f"lean={actual_oob} != expected={expected_oob_map[vname]}"
                    )

    # 3. VerifiedLowering.lean: Hir*View fields + OOB sentinels + HIR_STMT / CFG_TERM / CFG_EDGE maps
    vl_path = formal_root / "FermixFormal" / "VerifiedLowering.lean"
    if not vl_path.is_file():
        errors.append("missing Lean module: FermixFormal/VerifiedLowering.lean")
    else:
        vl_text = vl_path.read_text(encoding="utf-8")
        vl_structs = extract_lean_struct_fields(vl_text)
        for vname, proj_def in _HIR_LEAN_OOB_DEFS.items():
            if vname not in lean_views:
                continue
            expected_fields = lean_views[vname]
            if vname not in vl_structs:
                errors.append(f"VerifiedLowering.lean missing required view structure {vname}")
            elif vl_structs[vname] != expected_fields:
                errors.append(
                    f"VerifiedLowering.lean {vname} fields drifted from Stage-1: "
                    f"lean={vl_structs[vname]} != expected={expected_fields}"
                )
            if vname in expected_oob_map:
                actual_oob = extract_lean_oob_sentinel(vl_text, proj_def, after_none_arm=True)
                if actual_oob is None:
                    errors.append(
                        f"VerifiedLowering.lean missing required OOB sentinel in {proj_def}"
                    )
                elif actual_oob != expected_oob_map[vname]:
                    errors.append(
                        f"VerifiedLowering.lean {proj_def} OOB sentinel drifted from Stage-1: "
                        f"lean={actual_oob} != expected={expected_oob_map[vname]}"
                    )

        classifiers = (
            ("classifyHirStmtTag", _HIR_STMT_ALIASES, "HIR_STMT"),
            ("classifyCfgTermTag", _CFG_TERM_ALIASES, "CFG_TERM"),
            ("classifyCfgEdgeTag", _CFG_EDGE_ALIASES, "CFG_EDGE"),
        )
        for fn_name, aliases, group in classifiers:
            actual_map = extract_lean_tag_classifier_map(vl_text, fn_name, aliases)
            expected_map = snapshot["constants"][group]
            if actual_map != expected_map:
                errors.append(
                    f"VerifiedLowering.lean {fn_name} drifted from {group}: "
                    f"lean={actual_map} != expected={expected_map}"
                )

    return errors


_ABI_SYNC_PREFIXES = (
    "FMX_ABI_INCOMPAT_",
    "FMX_TRAP_RANGE_",
    "FMX_EXT_ID_",
    "FMX_ABI_ERR_",
)

_ABI_SYNC_EXACT = (
    "FMX_EXT_MAGIC",
    "FMX_EXT_CRITICAL_BIT",
    "FMX_EXT_MAX_NODES",
    "FMX_EXT_MAX_TOTAL_BYTES",
    "FMX_ABI_OK",
)


def _strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return "\n".join(line.split("//", 1)[0] for line in text.splitlines())


def _eval_c_int_expr(expr: str) -> int | None:
    """Safely parse integer literals and `(1u << N)` / `(-N)` C macro expressions."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    wraps = False
                    break
        if wraps:
            s = s[1:-1].strip()
        else:
            break
    # Strip leading type casts like (uint32_t)
    s = re.sub(r"^\(\s*(?:uint32_t|int32_t|uint64_t|int64_t|size_t|int|unsigned)\s*\)\s*", "", s)
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    m_shift = re.fullmatch(r"(\d+)[uUlL]*\s*<<\s*(\d+)[uUlL]*", s)
    if m_shift:
        return int(m_shift.group(1)) << int(m_shift.group(2))
    m_int = re.fullmatch(r"(-?(?:0x[0-9a-fA-F]+|\d+))[uUlL]*", s)
    if m_int:
        return int(m_int.group(1), 0)
    return None


def _is_tracked_abi_macro(name: str) -> bool:
    return name in _ABI_SYNC_EXACT or any(name.startswith(p) for p in _ABI_SYNC_PREFIXES)


def extract_c_abi_constants_with_errors(text: str) -> tuple[dict[str, int], list[str]]:
    """Extract tracked `#define FMX_*` integer constants and flag unparseable ones."""
    clean = _strip_c_comments(text)
    out: dict[str, int] = {}
    errors: list[str] = []
    # Requiring whitespace immediately after the macro name excludes function-like macros.
    for m in re.finditer(r"^\s*#define\s+([A-Z0-9_]+)\s+(.+?)\s*$", clean, re.MULTILINE):
        name, raw_val = m.group(1), m.group(2)
        if not _is_tracked_abi_macro(name):
            continue
        val = _eval_c_int_expr(raw_val)
        if val is None:
            errors.append(f"unparseable tracked C ABI constant {name}: {raw_val!r}")
        else:
            out[name] = val
    return out, errors


def extract_c_abi_constants(text: str) -> dict[str, int]:
    """Extract tracked `#define FMX_*` integer constants from `runtime/fermix_abi.h`."""
    consts, _ = extract_c_abi_constants_with_errors(text)
    return consts


def extract_c_struct_fields(text: str, struct_name: str) -> list[str] | None:
    """Extract field names in order from `typedef struct <name> { ... } <name>;`."""
    clean = _strip_c_comments(text)
    m = re.search(
        rf"typedef\s+struct\s+{re.escape(struct_name)}\s*\{{([^}}]*)\}}\s*{re.escape(struct_name)}\s*;",
        clean,
        re.DOTALL,
    )
    if not m:
        return None
    fields: list[str] = []
    for raw_decl in m.group(1).split(";"):
        decl = raw_decl.strip()
        if not decl:
            continue
        fm = re.search(r"([a-zA-Z_][a-zA-Z0-9_]*)\s*(?:\[[^\]]*\])?$", decl)
        if fm:
            fields.append(fm.group(1))
    return fields


def extract_lean_abi_constants_with_errors(text: str) -> tuple[dict[str, int], list[str]]:
    """Extract tracked `def FMX_* : (Nat|Int|UInt32) := <val>` and flag unparseable ones."""
    clean = _strip_lean_line_comments(text)
    out: dict[str, int] = {}
    errors: list[str] = []
    for m in re.finditer(r"^\s*def\s+([A-Z0-9_]+)\b(.*)$", clean, re.MULTILINE):
        name, rest = m.group(1), m.group(2)
        if not _is_tracked_abi_macro(name):
            continue
        vm = re.fullmatch(
            r"\s*:\s*(?:Nat|Int|UInt32)\s*:=\s*(-?(?:0x[0-9a-fA-F]+|\d+))\s*",
            rest,
        )
        if vm is None:
            errors.append(
                f"unparseable tracked Lean ABI constant {name}: {m.group(0).strip()!r}"
            )
        else:
            out[name] = int(vm.group(1), 0)
    return out, errors


def extract_lean_abi_constants(text: str) -> dict[str, int]:
    """Extract tracked `def FMX_* : (Nat|Int|UInt32) := <val>` from `ResilientABI.lean`."""
    consts, _ = extract_lean_abi_constants_with_errors(text)
    return consts


def check_fermix_abi_sync(fermix_root: Path, formal_root: Path) -> list[str]:
    """Verify `runtime/fermix_abi.h` constants and `FmxExtHeader` 5 fields match `ResilientABI.lean`."""
    errors: list[str] = []
    c_hdr_path = fermix_root / "runtime" / "fermix_abi.h"
    lean_abi_path = formal_root / "FermixFormal" / "ResilientABI.lean"

    if not c_hdr_path.is_file():
        return [f"missing C ABI header: {c_hdr_path}"]
    if not lean_abi_path.is_file():
        return [f"missing Lean ABI module: {lean_abi_path}"]

    c_text = c_hdr_path.read_text(encoding="utf-8")
    lean_text = lean_abi_path.read_text(encoding="utf-8")

    c_consts, c_parse_errors = extract_c_abi_constants_with_errors(c_text)
    lean_consts, lean_parse_errors = extract_lean_abi_constants_with_errors(lean_text)
    errors.extend(c_parse_errors)
    errors.extend(lean_parse_errors)

    if not c_consts:
        errors.append(f"parsed 0 tracked FMX_* constants from {c_hdr_path}")

    all_names = sorted(set(c_consts.keys()) | set(lean_consts.keys()))
    for name in all_names:
        in_c = name in c_consts
        in_lean = name in lean_consts
        if in_c and not in_lean:
            errors.append(
                f"ABI constant {name}={c_consts[name]} present in runtime/fermix_abi.h "
                f"but missing from FermixFormal/ResilientABI.lean"
            )
        elif in_lean and not in_c:
            errors.append(
                f"ABI constant {name}={lean_consts[name]} present in FermixFormal/ResilientABI.lean "
                f"but missing from runtime/fermix_abi.h"
            )
        elif c_consts[name] != lean_consts[name]:
            errors.append(
                f"ABI constant {name} drifted: "
                f"fermix_abi.h={c_consts[name]} != ResilientABI.lean={lean_consts[name]}"
            )

    c_ext_fields = extract_c_struct_fields(c_text, "FmxExtHeader")
    lean_structs = extract_lean_struct_fields(lean_text)
    lean_ext_fields = lean_structs.get("FmxExtHeader")
    if c_ext_fields is None:
        errors.append("runtime/fermix_abi.h missing typedef struct FmxExtHeader")
    elif lean_ext_fields is None:
        errors.append("FermixFormal/ResilientABI.lean missing structure FmxExtHeader")
    elif c_ext_fields != lean_ext_fields:
        errors.append(
            f"FmxExtHeader fields drifted: "
            f"fermix_abi.h={c_ext_fields} != ResilientABI.lean={lean_ext_fields}"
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
        help="Optional path to fermix repository root for live Stage-1 & C ABI cross-repo verification.",
    )
    args = parser.parse_args(argv)

    snapshot = json.loads(args.snapshot.read_text(encoding="utf-8"))
    errors: list[str] = []
    if args.fermix_root is not None:
        errors.extend(check_stage1_against_snapshot(args.fermix_root, snapshot))
        errors.extend(check_fermix_abi_sync(args.fermix_root, args.formal_root))
    errors.extend(check_lean_against_snapshot(args.formal_root, snapshot))

    if errors:
        # Deduplicate schema errors when both Stage-1 and Lean checks run.
        deduped = list(dict.fromkeys(errors))
        print("verify_ir_contract_sync: FAILED", file=sys.stderr)
        for err in deduped:
            print(f"  - {err}", file=sys.stderr)
        return 1

    tier1_n = len(snapshot["lean_proved_views"])
    tier2_n = len(snapshot["stage1_structural_views"])
    mode = "cross-repo+abi+lean" if args.fermix_root is not None else "snapshot+lean"
    print(
        f"verify_ir_contract_sync: OK ({mode}; "
        f"{tier1_n} lean-proved, {tier2_n} stage1-structural [lean_verified=false])"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
