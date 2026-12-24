#!/usr/bin/env python3
"""Pure-Python offline validator for `fmx-tv` translation-validation witnesses.

Validates JSON witnesses against the machine-readable schemas in `schemas/`
(`fmx-tv-v1`, `fmx-tv-v2`, `fmx-tv-v3`, and the draft `fmx-tv-backend-v1`)
plus structural invariants that mirror the Lean decoders/validators, without
requiring `lean` or `lake`.

Usage:
    python3 tools/validate_tv_schema.py path/to/witness.json
    python3 tools/validate_tv_schema.py --schema schemas/fmx-tv-v1.schema.json path.json

Exit codes:
    0  witness passes schema + structural invariants
    1  witness is schema-valid JSON but fails schema/invariants
    2  usage error, missing file, invalid JSON, or unsupported schema
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
SCHEMA_DIR = ROOT / "schemas"

SCHEMA_FILES = {
    "fmx-tv-v1": "fmx-tv-v1.schema.json",
    "fmx-tv-v2": "fmx-tv-v2.schema.json",
    "fmx-tv-v3": "fmx-tv-v3.schema.json",
    "fmx-tv-backend-v1": "fmx-tv-backend-v1.schema.json",
}

CURSOR_WIDTHS = {
    "idx": 1,
    "load_u16_le": 2,
    "load_u32_le": 4,
    "load_u64_le": 8,
    "copy_8": 8,
    "copy_16": 16,
}


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _json_equal(a: Any, b: Any) -> bool:
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    return a == b


def _resolve_ref(ref: str, root: dict[str, Any]) -> dict[str, Any]:
    if not ref.startswith("#/"):
        raise ValueError(f"unsupported $ref: {ref}")
    node: Any = root
    for part in ref[2:].split("/"):
        if not isinstance(node, dict) or part not in node:
            raise ValueError(f"unresolvable $ref: {ref}")
        node = node[part]
    if not isinstance(node, dict):
        raise TypeError(f"$ref target is not an object schema: {ref}")
    return node


def validate_schema(
    instance: Any,
    schema: dict[str, Any],
    root: dict[str, Any] | None = None,
    path: str = "$",
) -> list[str]:
    """Validate `instance` against a JSON Schema 2020-12 subset."""
    if root is None:
        root = schema
    errors: list[str] = []

    if "$ref" in schema:
        ref_schema = _resolve_ref(str(schema["$ref"]), root)
        return validate_schema(instance, ref_schema, root, path)

    if "oneOf" in schema:
        branches = schema["oneOf"]
        matches = [
            branch
            for branch in branches
            if not validate_schema(instance, branch, root, path)
        ]
        if len(matches) != 1:
            errors.append(f"{path}: expected exactly one oneOf branch match, got {len(matches)}")
        return errors

    if "anyOf" in schema:
        if not any(not validate_schema(instance, branch, root, path) for branch in schema["anyOf"]):
            errors.append(f"{path}: no anyOf branch matched")
        return errors

    if "allOf" in schema:
        for branch in schema["allOf"]:
            errors.extend(validate_schema(instance, branch, root, path))
        return errors

    if "not" in schema:
        if not validate_schema(instance, schema["not"], root, path):
            errors.append(f"{path}: must not match forbidden schema")
        return errors

    if "const" in schema and not _json_equal(instance, schema["const"]):
        errors.append(f"{path}: expected const {schema['const']!r}, got {instance!r}")

    if "enum" in schema and not any(
        _json_equal(instance, option) for option in schema["enum"]
    ):
        errors.append(f"{path}: value {instance!r} not in enum {schema['enum']!r}")

    expected_type = schema.get("type")
    if expected_type is not None:
        allowed = [expected_type] if isinstance(expected_type, str) else list(expected_type)
        if not any(_matches_type(instance, t) for t in allowed):
            errors.append(f"{path}: expected type {expected_type}, got {type(instance).__name__}")
            return errors

    if isinstance(instance, dict):
        required = schema.get("required", [])
        for key in required:
            if key not in instance:
                errors.append(f"{path}: missing required field `{key}`")
        properties = schema.get("properties", {})
        for key, subschema in properties.items():
            if key in instance:
                errors.extend(validate_schema(instance[key], subschema, root, f"{path}.{key}"))
        additional = schema.get("additionalProperties", True)
        if additional is False:
            for key in instance:
                if key not in properties:
                    errors.append(f"{path}: unknown field `{key}`")
        elif isinstance(additional, dict):
            for key, value in instance.items():
                if key not in properties:
                    errors.extend(validate_schema(value, additional, root, f"{path}.{key}"))
    elif isinstance(instance, list):
        min_items = schema.get("minItems")
        if min_items is not None and len(instance) < min_items:
            errors.append(f"{path}: expected at least {min_items} items, got {len(instance)}")
        max_items = schema.get("maxItems")
        if max_items is not None and len(instance) > max_items:
            errors.append(f"{path}: expected at most {max_items} items, got {len(instance)}")
        items = schema.get("items")
        if isinstance(items, dict):
            for idx, item in enumerate(instance):
                errors.extend(validate_schema(item, items, root, f"{path}[{idx}]"))
    elif isinstance(instance, str):
        min_length = schema.get("minLength")
        if min_length is not None and len(instance) < min_length:
            errors.append(f"{path}: string shorter than minLength {min_length}")
        pattern = schema.get("pattern")
        if pattern is not None and not re.search(pattern, instance):
            errors.append(f"{path}: string does not match pattern {pattern!r}")
    elif _is_int(instance):
        minimum = schema.get("minimum")
        if minimum is not None and instance < minimum:
            errors.append(f"{path}: value {instance} below minimum {minimum}")
        maximum = schema.get("maximum")
        if maximum is not None and instance > maximum:
            errors.append(f"{path}: value {instance} above maximum {maximum}")
    return errors


def _matches_type(instance: Any, expected: str) -> bool:
    if expected == "object":
        return isinstance(instance, dict)
    if expected == "array":
        return isinstance(instance, list)
    if expected == "string":
        return isinstance(instance, str)
    if expected == "integer":
        return _is_int(instance)
    if expected == "number":
        return (isinstance(instance, (int, float)) and not isinstance(instance, bool))
    if expected == "boolean":
        return isinstance(instance, bool)
    if expected == "null":
        return instance is None
    return False


def check_invariants(payload: dict[str, Any]) -> list[str]:
    """Cross-field structural invariants mirroring Lean decoders/validators."""
    errors: list[str] = []
    schema = payload.get("schema")
    if schema == "fmx-tv-v2":
        errors.extend(_check_v2_invariants(payload))
    elif schema == "fmx-tv-v3":
        errors.extend(_check_v3_invariants(payload))
    elif schema == "fmx-tv-backend-v1":
        errors.extend(_check_backend_invariants(payload))
    return errors


def _check_v2_invariants(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    if payload.get("kind") != "cursor-bce":
        return errors
    guard = payload["guard"]
    pos, margin, length = guard["pos"], guard["margin"], guard["len"]
    for idx, access in enumerate(payload["accesses"]):
        op = access["op"]
        width = access["width"]
        expected_width = CURSOR_WIDTHS.get(op)
        if expected_width is not None and width != expected_width:
            errors.append(
                f"$.accesses[{idx}]: op `{op}` requires width {expected_width}, got {width}"
            )
        if access["elided"]:
            if pos + margin > length:
                errors.append(
                    f"$.accesses[{idx}]: elided access under violated guard "
                    f"({pos} + {margin} > {length})"
                )
            if access["offset"] + width > margin:
                errors.append(
                    f"$.accesses[{idx}]: elided access offset+width "
                    f"({access['offset']} + {width}) exceeds margin {margin}"
                )
    return errors


def _check_v3_invariants(payload: dict[str, Any]) -> list[str]:
    kind = payload.get("kind")
    if kind == "cfg":
        return _check_cfg(payload)
    if kind == "core-ir":
        return _check_core_ir(payload)
    if kind == "c23-refinement":
        return _check_c23(payload)
    if kind == "flatten-audit":
        return _check_flatten(payload)
    if kind == "borrow-slice":
        return _check_borrow_slice(payload)
    if kind == "source-cross-check":
        return _check_cross_check(payload)
    return []


def _check_cfg(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    for f_idx, fn in enumerate(payload["functions"]):
        blocks = {b["id"]: b for b in fn["blocks"]}
        entry = fn["entry"]
        if entry not in blocks:
            errors.append(f"$.functions[{f_idx}]: entry block {entry} does not exist")
        elif not blocks[entry]["reachable"]:
            errors.append(f"$.functions[{f_idx}]: entry block {entry} is not reachable")
        sym_count = len(fn["symbols"])
        for b_idx, block in enumerate(fn["blocks"]):
            for key in ("moveIn", "moveOut", "initIn", "initOut"):
                if len(block[key]) != sym_count:
                    errors.append(
                        f"$.functions[{f_idx}].blocks[{b_idx}].{key}: "
                        f"length {len(block[key])} != symbol count {sym_count}"
                    )
    return errors


def _check_core_ir(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    instances: dict[str, tuple[str, tuple[str, ...]]] = {}
    for f_idx, fn in enumerate(payload["functions"]):
        if not fn["name"] or not fn["mangledName"]:
            errors.append(f"$.functions[{f_idx}]: name and mangledName must be non-empty")
        if fn["surfaceOpCount"] > 0 and fn["coreOpCount"] == 0:
            errors.append(
                f"$.functions[{f_idx}]: surfaceOpCount > 0 requires coreOpCount > 0"
            )
        for s_idx, step in enumerate(fn["loweringSteps"]):
            pass_name = step["pass"]
            prefix = f"$.functions[{f_idx}].loweringSteps[{s_idx}]"
            if pass_name == "match_enum":
                if step["variantCount"] == 0:
                    errors.append(f"{prefix}: variantCount must be > 0")
                if not step["exhaustive"]:
                    errors.append(f"{prefix}: match_enum requires exhaustive == true")
                if step["coveredVariants"] < step["variantCount"] and not step["hasWildcard"]:
                    errors.append(f"{prefix}: non-exhaustive match_enum without wildcard")
            elif pass_name == "try_catch":
                if not step["errDefersRunBeforeReturn"]:
                    errors.append(f"{prefix}: errDefersRunBeforeReturn must be true")
                if step["fallibleCalls"] > (
                    step["catchHandlers"] + step["errPropagations"]
                ):
                    errors.append(f"{prefix}: uncaught fallible calls")
            elif pass_name == "closure_env":
                if step["escaping"]:
                    errors.append(f"{prefix}: escaping closure is forbidden")
                if not step["closureName"]:
                    errors.append(f"{prefix}: closureName must be non-empty")
                if step["envStructFields"] != len(step["capturedSyms"]):
                    errors.append(f"{prefix}: envStructFields must equal capturedSyms length")
            elif pass_name == "monomorph":
                if not step["templateName"] or not step["typeArgs"] or not step["instanceName"]:
                    errors.append(f"{prefix}: templateName/typeArgs/instanceName must be non-empty")
                sig = (step["templateName"], tuple(step["typeArgs"]))
                prev = instances.get(step["instanceName"])
                if prev is not None and prev != sig:
                    errors.append(f"{prefix}: conflicting duplicate instanceName")
                instances[step["instanceName"]] = sig
            elif pass_name == "anf_seq":
                if step["evalOrder"] != "left-to-right":
                    errors.append(f"{prefix}: anf_seq requires evalOrder == 'left-to-right'")
                if step["bindingCount"] <= 0:
                    errors.append(f"{prefix}: anf_seq requires bindingCount > 0")
    return errors


def _check_c23(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    flags = payload["compilerFlags"]
    if "-std=c23" not in flags or "-fwrapv" not in flags:
        errors.append("$.compilerFlags: must contain both '-std=c23' and '-fwrapv'")
    for f_idx, fn in enumerate(payload["functions"]):
        prefix = f"$.functions[{f_idx}]"
        if not fn["name"]:
            errors.append(f"{prefix}: name must be non-empty")
        if not fn["wrapvEnabled"]:
            errors.append(f"{prefix}: wrapvEnabled must be true")
        for counter in (
            "rawUnalignedDerefCount",
            "signedOverflowUbCount",
            "uninitReadCount",
            "danglingEscapeCount",
        ):
            if fn[counter] != 0:
                errors.append(f"{prefix}.{counter}: must be 0")
        frame_slots: set[str] = set()
        for fr_idx, frame in enumerate(fn["stackFrames"]):
            fprefix = f"{prefix}.stackFrames[{fr_idx}]"
            if not frame["slot"]:
                errors.append(f"{fprefix}: slot must be non-empty")
            if frame["sizeBytes"] <= 0:
                errors.append(f"{fprefix}: sizeBytes must be > 0")
            if frame["alignBytes"] not in (1, 2, 4, 8, 16):
                errors.append(f"{fprefix}: invalid alignBytes {frame['alignBytes']}")
            if not frame["initBeforeRead"]:
                errors.append(f"{fprefix}: initBeforeRead must be true")
            if frame["escapesFrame"]:
                errors.append(f"{fprefix}: escapesFrame must be false")
            frame_slots.add(frame["slot"])
        for op_idx, op in enumerate(fn["ops"]):
            op_kind = op["kind"]
            oprefix = f"{prefix}.ops[{op_idx}]"
            if op_kind == "arith_wrapv":
                if not op["signedWrapDefined"] or not op["coreOp"] or not op["c23Expr"]:
                    errors.append(f"{oprefix}: invalid arith_wrapv op")
            elif op_kind == "memcpy_fixed":
                if op["widthBytes"] not in (1, 2, 4, 8, 16):
                    errors.append(f"{oprefix}: invalid memcpy_fixed widthBytes")
                if op["alignedRequired"] or not op["boundsGuarded"] or not op["nonOverlapping"]:
                    errors.append(f"{oprefix}: invalid memcpy_fixed flags")
            elif op_kind == "bounds_access":
                if not op["checkedOrElided"] or not op["oobTraps"]:
                    errors.append(f"{oprefix}: invalid bounds_access flags")
            elif op_kind == "stack_read" and (
                not op["initialized"] or op["slot"] not in frame_slots
            ):
                errors.append(f"{oprefix}: uninitialized or unknown stack_read slot")
    return errors


def _check_flatten(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    if not any(fn["flattenAnnotated"] for fn in payload["functions"]):
        errors.append("$.functions: at least one flattenAnnotated function is required")
    for f_idx, fn in enumerate(payload["functions"]):
        prefix = f"$.functions[{f_idx}]"
        if not fn["flattenAnnotated"]:
            continue
        if not fn["name"]:
            errors.append(f"{prefix}: name must be non-empty")
        if fn["escapeMax"] != "NoEscape":
            errors.append(f"{prefix}: escapeMax must be NoEscape")
        if any(sym["escape"] != "NoEscape" for sym in fn["symbols"]):
            errors.append(f"{prefix}: every symbol escape must be NoEscape")
        if not fn["aliasingDisjoint"]:
            errors.append(f"{prefix}: aliasingDisjoint must be true")
        if fn["indirectCallCount"] != 0:
            errors.append(f"{prefix}: indirectCallCount must be 0")
        if fn["topIntervalCount"] != 0:
            errors.append(f"{prefix}: topIntervalCount must be 0")
        if fn["residualAssertCount"] != 0:
            errors.append(f"{prefix}: residualAssertCount must be 0")
        if fn["effectMask"] != 0:
            errors.append(f"{prefix}: effectMask must be 0")
    return errors


def _check_borrow_slice(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    for f_idx, fn in enumerate(payload["functions"]):
        prefix = f"$.functions[{f_idx}]"
        if not fn["name"]:
            errors.append(f"{prefix}: name must be non-empty")
        for p_idx, param in enumerate(fn["params"]):
            if not param["name"]:
                errors.append(f"{prefix}.params[{p_idx}]: name must be non-empty")
            if param["mode"] in ("in", "inBorrow") and param["mutated"]:
                errors.append(f"{prefix}.params[{p_idx}]: `in` parameter must not be mutated")
            if (
                fn["flattenAnnotated"]
                and param["mode"] == "byVal"
                and param["sizeBytes"] > 64
            ):
                errors.append(f"{prefix}.params[{p_idx}]: @flatten byVal exceeds 64 bytes")
        for c_idx, site in enumerate(fn["callSites"]):
            if not site["callee"]:
                errors.append(f"{prefix}.callSites[{c_idx}]: callee must be non-empty")
        for s_idx, view in enumerate(fn["slices"]):
            if not view["name"]:
                errors.append(f"{prefix}.slices[{s_idx}]: name must be non-empty")
            if view["escapesScope"]:
                errors.append(f"{prefix}.slices[{s_idx}]: escaping slice view is forbidden")
    return errors


def _check_cross_check(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    functions = payload.get("functions", [])
    if not any(fn.get("flattenAnnotated") for fn in functions):
        errors.append(
            "$.functions: source-cross-check requires at least one flattenAnnotated function"
        )
    return errors


def _check_backend_invariants(payload: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    for f_idx, fn in enumerate(payload["functions"]):
        prefix = f"$.functions[{f_idx}]"
        frame = fn["frame"]
        if fn["wordBits"] != 64:
            errors.append(f"{prefix}.wordBits: must be 64")
        slot_names: set[str] = set()
        for s_idx, slot in enumerate(frame["slots"]):
            sprefix = f"{prefix}.frame.slots[{s_idx}]"
            if not slot["slot"]:
                errors.append(f"{sprefix}.slot: must be non-empty")
            if slot["slot"] in slot_names:
                errors.append(f"{sprefix}.slot: duplicate slot name `{slot['slot']}`")
            slot_names.add(slot["slot"])
            if slot["widthBits"] != 64:
                errors.append(f"{sprefix}.widthBits: must be 64")
            if slot["offsetBytes"] % 8 != 0:
                errors.append(f"{sprefix}.offsetBytes: must be 8-byte aligned")
            if slot["offsetBytes"] + 8 > frame["maxStackBytes"]:
                errors.append(f"{sprefix}: slot exceeds frame.maxStackBytes")
            if not slot["aligned"]:
                errors.append(f"{sprefix}.aligned: must be true")
        for i_idx, instr in enumerate(fn["instructions"]):
            iprefix = f"{prefix}.instructions[{i_idx}]"
            if instr["op"] in ("load64", "store64"):
                slot_name = instr.get("slot")
                if slot_name not in slot_names:
                    errors.append(f"{iprefix}: unknown frame slot {slot_name!r}")
    return errors


def load_schema(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise TypeError(f"schema at {path} is not a JSON object")
    return data


def schema_file_for_payload(payload: Any) -> Path | None:
    if not isinstance(payload, dict):
        return None
    schema_id = payload.get("schema")
    if not isinstance(schema_id, str):
        return None
    filename = SCHEMA_FILES.get(schema_id)
    if filename is None:
        return None
    return SCHEMA_DIR / filename


def validate_payload(
    payload: Any,
    schema_dir: Path = SCHEMA_DIR,
    explicit_schema: Path | None = None,
) -> list[str]:
    """Validate a decoded JSON payload; returns a list of error strings."""
    if not isinstance(payload, dict):
        return ["$: top-level witness must be a JSON object"]
    schema_path = explicit_schema
    if schema_path is None:
        schema_id = payload.get("schema")
        filename = SCHEMA_FILES.get(schema_id) if isinstance(schema_id, str) else None
        if filename is None:
            return [f"$: unsupported or missing `schema` value {schema_id!r}"]
        schema_path = schema_dir / filename
    if not schema_path.is_file():
        return [f"$: schema file not found: {schema_path}"]
    schema = load_schema(schema_path)
    errors = validate_schema(payload, schema)
    if not errors:
        errors.extend(check_invariants(payload))
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate fmx-tv witness JSON offline.")
    parser.add_argument("witness", type=Path, help="Path to witness JSON file")
    parser.add_argument("--schema", type=Path, default=None, help="Explicit schema JSON path")
    args = parser.parse_args(argv)

    if not args.witness.is_file():
        print(f"ERROR: witness file not found: {args.witness}", file=sys.stderr)
        return 2
    try:
        payload = json.loads(args.witness.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        print(f"ERROR: invalid JSON in {args.witness}: {exc}", file=sys.stderr)
        return 2
    if args.schema is not None and not args.schema.is_file():
        print(f"ERROR: schema file not found: {args.schema}", file=sys.stderr)
        return 2

    errors = validate_payload(payload, explicit_schema=args.schema)
    if errors:
        print(f"INVALID: {args.witness}", file=sys.stderr)
        for error in errors:
            print(f"  - {error}", file=sys.stderr)
        return 1
    print(f"VALID: {args.witness}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
