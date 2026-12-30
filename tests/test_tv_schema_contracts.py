"""Offline positive/negative contract tests for `tools/validate_tv_schema.py`."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


validator = load_module("validate_tv_schema", ROOT / "tools" / "validate_tv_schema.py")


def v1_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v1",
        "name": "defer_inline_print",
        "surface": {
            "op": "seq",
            "s1": {"op": "defer", "body": {"op": "builtinPrint", "val": 42}},
            "s2": {"op": "retOk", "val": 0},
        },
        "lowered": {
            "op": "seq",
            "s1": {"op": "builtinPrint", "val": 42},
            "s2": {"op": "retOk", "val": 0},
        },
    }


def v2_drop_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v2",
        "kind": "drop",
        "name": "cond_move_taken",
        "surface": {
            "op": "seq",
            "s1": {"op": "varDecl", "varId": 0},
            "s2": {
                "op": "branch",
                "cond": True,
                "t": {"op": "sinkMove", "varId": 0},
                "e": {"op": "nop"},
            },
        },
        "lowered": {
            "op": "seq",
            "s1": {"op": "flagSet", "varId": 0},
            "s2": {"op": "ifFlagDrop", "varId": 0},
        },
    }


def v2_bce_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v2",
        "kind": "bce",
        "name": "guarded_loop",
        "surface": {"op": "checkedLoop", "bound": 2, "len": 4},
        "lowered": {"op": "uncheckedLoop", "bound": 2},
    }


def v2_cursor_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v2",
        "kind": "cursor-bce",
        "name": "cursor_ok",
        "guard": {"pos": 0, "margin": 16, "len": 64},
        "accesses": [
            {"op": "idx", "offset": 0, "width": 1, "elided": True},
            {"op": "load_u64_le", "offset": 8, "width": 8, "elided": True},
        ],
    }


def v3_cfg_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "cfg",
        "source": "examples/cfg.fmx",
        "functions": [
            {
                "name": "f",
                "entry": 0,
                "symbols": [
                    {
                        "id": 0,
                        "name": "x",
                        "isDrop": False,
                        "isUninitBuf": False,
                        "bufLen": 0,
                    }
                ],
                "blocks": [
                    {
                        "id": 0,
                        "reachable": True,
                        "terminator": "return",
                        "succs": [],
                        "moveIn": [1],
                        "moveOut": [2],
                        "initIn": [1],
                        "initOut": [1],
                        "ops": [{"op": "decl", "sym": 0}],
                    }
                ],
            }
        ],
    }


def v3_core_ir_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "core-ir",
        "source": "examples/core_ir.fmx",
        "functions": [
            {
                "name": "f",
                "isGenericInstance": False,
                "mangledName": "fmx_f",
                "surfaceOpCount": 2,
                "coreOpCount": 3,
                "loweringSteps": [
                    {
                        "pass": "match_enum",
                        "enumName": "Opt",
                        "variantCount": 2,
                        "coveredVariants": 2,
                        "hasWildcard": False,
                        "exhaustive": True,
                    },
                    {
                        "pass": "try_catch",
                        "fallibleCalls": 1,
                        "catchHandlers": 1,
                        "errPropagations": 0,
                        "errDefersRunBeforeReturn": True,
                    },
                    {
                        "pass": "closure_env",
                        "closureName": "closure_0",
                        "capturedSyms": ["x"],
                        "escaping": False,
                        "envStructFields": 1,
                    },
                    {
                        "pass": "monomorph",
                        "templateName": "id",
                        "typeArgs": ["i64"],
                        "instanceName": "id__i64",
                        "topoOrderIndex": 0,
                    },
                    {
                        "pass": "anf_seq",
                        "evalOrder": "left-to-right",
                        "bindingCount": 3,
                    },
                ],
            }
        ],
    }


def v3_c23_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "c23-refinement",
        "source": "examples/c23.fmx",
        "compilerFlags": ["-std=c23", "-fwrapv"],
        "functions": [
            {
                "name": "f",
                "wrapvEnabled": True,
                "stackFrames": [
                    {
                        "slot": "tmp",
                        "sizeBytes": 8,
                        "alignBytes": 8,
                        "initBeforeRead": True,
                        "escapesFrame": False,
                    }
                ],
                "ops": [
                    {
                        "kind": "arith_wrapv",
                        "coreOp": "add",
                        "c23Expr": "x + y",
                        "signedWrapDefined": True,
                    },
                    {
                        "kind": "memcpy_fixed",
                        "widthBytes": 8,
                        "alignedRequired": False,
                        "boundsGuarded": True,
                        "nonOverlapping": True,
                    },
                    {
                        "kind": "bounds_access",
                        "checkedOrElided": True,
                        "oobTraps": True,
                    },
                    {
                        "kind": "stack_read",
                        "slot": "tmp",
                        "initialized": True,
                    },
                ],
                "rawUnalignedDerefCount": 0,
                "signedOverflowUbCount": 0,
                "uninitReadCount": 0,
                "danglingEscapeCount": 0,
            }
        ],
    }


def v3_flatten_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "flatten-audit",
        "source": "examples/flatten_ok.fmx",
        "functions": [
            {
                "name": "dot_product",
                "flattenAnnotated": True,
                "escapeMax": "NoEscape",
                "aliasingDisjoint": True,
                "indirectCallCount": 0,
                "topIntervalCount": 0,
                "residualAssertCount": 0,
                "effectMask": 0,
                "symbols": [{"name": "x", "escape": "NoEscape"}],
            }
        ],
    }


def v3_borrow_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "borrow-slice",
        "source": "examples/borrow_slice_ok.fmx",
        "functions": [
            {
                "name": "hot_dot",
                "flattenAnnotated": True,
                "params": [
                    {
                        "name": "a",
                        "mode": "in",
                        "sizeBytes": 256,
                        "mutated": False,
                    },
                    {
                        "name": "n",
                        "mode": "byVal",
                        "sizeBytes": 8,
                        "mutated": False,
                    },
                ],
                "callSites": [
                    {
                        "callee": "sum_pair",
                        "args": [
                            {"root": 0, "mode": "in"},
                            {"root": 0, "mode": "in"},
                        ],
                    }
                ],
                "slices": [
                    {
                        "name": "win",
                        "root": 0,
                        "kind": "readSlice",
                        "escapesScope": False,
                    }
                ],
            }
        ],
    }


def v3_crosscheck_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "source-cross-check",
        "source": "examples/subslice_ok.fmx",
        "allowedCallees": ["memcpy"],
        "functions": [
            {
                "name": "parse_wire",
                "flattenAnnotated": True,
                "paramModes": ["in", "inout", "byVal"],
                "guardCount": 1,
                "deferCount": 0,
                "returnCount": 2,
                "topIntervalCount": 0,
            }
        ],
    }


def v3_subk_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-v3",
        "kind": "subk-bce",
        "source": "examples/subk_ok.fmx",
        "windowChecks": [
            {
                "name": "w1",
                "idx": 6,
                "len": 10,
                "k": 4,
                "strict": False,
                "elided": True,
            }
        ],
        "vsetvlChecks": [
            {
                "name": "v1",
                "rem": 9223372036854775813,
                "maxVl": 16,
                "emittedVl": 16,
            }
        ],
    }


def backend_payload() -> dict[str, Any]:
    return {
        "schema": "fmx-tv-backend-v1",
        "kind": "backend-tv",
        "name": "add64_frame",
        "functions": [
            {
                "name": "add64",
                "wordBits": 64,
                "frame": {
                    "maxStackBytes": 16,
                    "slots": [
                        {
                            "slot": "arg0",
                            "widthBits": 64,
                            "offsetBytes": 0,
                            "aligned": True,
                        }
                    ],
                },
                "instructions": [
                    {"op": "load64", "dst": "r0", "slot": "arg0"},
                    {"op": "add_wrapv", "dst": "r0", "lhs": "r0", "rhs": "r1"},
                    {"op": "ret", "value": "r0"},
                ],
            }
        ],
    }


class PositiveContractTests(unittest.TestCase):
    def test_all_positive_fixtures_validate(self) -> None:
        fixtures = {
            "v1": v1_payload(),
            "v2_drop": v2_drop_payload(),
            "v2_bce": v2_bce_payload(),
            "v2_cursor": v2_cursor_payload(),
            "v3_cfg": v3_cfg_payload(),
            "v3_core_ir": v3_core_ir_payload(),
            "v3_c23": v3_c23_payload(),
            "v3_flatten": v3_flatten_payload(),
            "v3_borrow": v3_borrow_payload(),
            "v3_crosscheck": v3_crosscheck_payload(),
            "v3_subk": v3_subk_payload(),
            "backend": backend_payload(),
        }
        for name, payload in fixtures.items():
            with self.subTest(name=name):
                self.assertEqual(validator.validate_payload(payload), [])


class NegativeContractTests(unittest.TestCase):
    def test_v1_rejects_unknown_op_and_defer_in_lowered(self) -> None:
        bad = v1_payload()
        bad["surface"] = {"op": "bogus"}
        self.assertTrue(validator.validate_payload(bad))

        bad_lowered = v1_payload()
        bad_lowered["lowered"] = {"op": "defer", "body": {"op": "skip"}}
        self.assertTrue(validator.validate_payload(bad_lowered))

    def test_v2_rejects_surface_only_op_in_lowered_and_bad_cursor_width(self) -> None:
        bad_drop = v2_drop_payload()
        bad_drop["lowered"] = {"op": "sinkMove", "varId": 0}
        self.assertTrue(validator.validate_payload(bad_drop))

        bad_cursor = v2_cursor_payload()
        bad_cursor["accesses"][1]["width"] = 4
        errors = validator.validate_payload(bad_cursor)
        self.assertTrue(any("requires width 8" in error for error in errors))

        bad_guard = v2_cursor_payload()
        bad_guard["accesses"][0]["elided"] = True
        bad_guard["guard"] = {"pos": 60, "margin": 16, "len": 64}
        self.assertTrue(validator.validate_payload(bad_guard))

    def test_v3_cfg_rejects_missing_entry_and_lat_out_of_range(self) -> None:
        missing_entry = v3_cfg_payload()
        missing_entry["functions"][0]["entry"] = 3
        self.assertTrue(validator.validate_payload(missing_entry))

        bad_lat = v3_cfg_payload()
        bad_lat["functions"][0]["blocks"][0]["moveIn"] = [4]
        self.assertTrue(validator.validate_payload(bad_lat))

        bad_len = v3_cfg_payload()
        bad_len["functions"][0]["blocks"][0]["moveOut"] = []
        self.assertTrue(validator.validate_payload(bad_len))

    def test_v3_core_ir_rejects_non_exhaustive_and_escaping_closure(self) -> None:
        bad_match = v3_core_ir_payload()
        bad_match["functions"][0]["loweringSteps"][0]["hasWildcard"] = False
        bad_match["functions"][0]["loweringSteps"][0]["coveredVariants"] = 1
        self.assertTrue(validator.validate_payload(bad_match))

        bad_closure = v3_core_ir_payload()
        bad_closure["functions"][0]["loweringSteps"][2]["escaping"] = True
        self.assertTrue(validator.validate_payload(bad_closure))

    def test_v3_core_ir_rejects_invalid_anf_seq(self) -> None:
        bad_order = v3_core_ir_payload()
        bad_order["functions"][0]["loweringSteps"][4]["evalOrder"] = "right-to-left"
        self.assertTrue(validator.validate_payload(bad_order))

        bad_zero = v3_core_ir_payload()
        bad_zero["functions"][0]["loweringSteps"][4]["bindingCount"] = 0
        self.assertTrue(validator.validate_payload(bad_zero))

        bad_extra = v3_core_ir_payload()
        bad_extra["functions"][0]["loweringSteps"][4]["extra"] = True
        self.assertTrue(validator.validate_payload(bad_extra))

        missing_count = v3_core_ir_payload()
        del missing_count["functions"][0]["loweringSteps"][4]["bindingCount"]
        self.assertTrue(validator.validate_payload(missing_count))

        # Direct invariant check (bypassing JSON Schema)
        self.assertTrue(validator._check_core_ir(bad_order))
        self.assertTrue(validator._check_core_ir(bad_zero))

    def test_v3_c23_rejects_missing_flag_and_ub_counter(self) -> None:
        bad_flags = v3_c23_payload()
        bad_flags["compilerFlags"] = ["-std=c23"]
        self.assertTrue(validator.validate_payload(bad_flags))

        bad_counter = v3_c23_payload()
        bad_counter["functions"][0]["uninitReadCount"] = 1
        self.assertTrue(validator.validate_payload(bad_counter))

    def test_v3_flatten_rejects_escape_and_missing_annotation(self) -> None:
        bad = v3_flatten_payload()
        bad["functions"][0]["symbols"][0]["escape"] = "ArgEscape"
        self.assertTrue(validator.validate_payload(bad))

        bad_none = v3_flatten_payload()
        bad_none["functions"][0]["flattenAnnotated"] = False
        self.assertTrue(validator.validate_payload(bad_none))

    def test_v3_borrow_rejects_mutated_in_and_large_flatten_byval(self) -> None:
        bad_mut = v3_borrow_payload()
        bad_mut["functions"][0]["params"][0]["mutated"] = True
        self.assertTrue(validator.validate_payload(bad_mut))

        bad_byval = v3_borrow_payload()
        bad_byval["functions"][0]["params"][1]["sizeBytes"] = 128
        self.assertTrue(validator.validate_payload(bad_byval))

    def test_v3_crosscheck_rejects_empty_and_bad_param_mode(self) -> None:
        empty = v3_crosscheck_payload()
        empty["functions"] = []
        self.assertTrue(validator.validate_payload(empty))

        bad_mode = v3_crosscheck_payload()
        bad_mode["functions"][0]["paramModes"] = ["in", "unknown", "byVal"]
        self.assertTrue(validator.validate_payload(bad_mode))

        missing_name = v3_crosscheck_payload()
        del missing_name["functions"][0]["name"]
        self.assertTrue(validator.validate_payload(missing_name))

        legacy_key = v3_crosscheck_payload()
        legacy_key["functions"][0]["params"] = [
            {"name": "a", "mode": "in", "sizeBytes": 16, "mutated": False}
        ]
        self.assertTrue(validator.validate_payload(legacy_key))

        for field, value in (
            ("flattenAnnotated", "true"),
            ("guardCount", "1"),
            ("guardCount", -1),
            ("deferCount", "0"),
            ("returnCount", "2"),
            ("topIntervalCount", "0"),
        ):
            with self.subTest(field=field, value=value):
                mistyped = v3_crosscheck_payload()
                mistyped["functions"][0][field] = value
                self.assertTrue(validator.validate_payload(mistyped))

    def test_v3_subk_bce_rejects_vsetvl_u64_overflow(self) -> None:
        for field in ("rem", "maxVl"):
            with self.subTest(field=field):
                overflow = v3_subk_payload()
                overflow["vsetvlChecks"][0][field] = 2**64
                errors = validator.validate_payload(overflow)
                self.assertTrue(errors)

        edge = v3_subk_payload()
        edge["vsetvlChecks"][0]["rem"] = 2**64 - 1
        edge["vsetvlChecks"][0]["maxVl"] = 2**64 - 1
        edge["vsetvlChecks"][0]["emittedVl"] = 2**64 - 1
        self.assertEqual(validator.validate_payload(edge), [])

    def test_backend_rejects_wrong_word_and_misaligned_slot(self) -> None:
        bad_word = backend_payload()
        bad_word["functions"][0]["wordBits"] = 32
        self.assertTrue(validator.validate_payload(bad_word))

        bad_align = backend_payload()
        bad_align["functions"][0]["frame"]["slots"][0]["offsetBytes"] = 4
        self.assertTrue(validator.validate_payload(bad_align))

        bad_slot = backend_payload()
        bad_slot["functions"][0]["instructions"][0]["slot"] = "ghost"
        self.assertTrue(validator.validate_payload(bad_slot))

    def test_unknown_schema_and_non_object_rejected(self) -> None:
        self.assertTrue(validator.validate_payload({"schema": "fmx-tv-v9"}))
        self.assertTrue(validator.validate_payload([]))


class CliTests(unittest.TestCase):
    def _run(self, argv: list[str]) -> int:
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            return int(validator.main(argv))

    def test_cli_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            good = tmp / "good.json"
            good.write_text(json.dumps(v1_payload()), encoding="utf-8")
            self.assertEqual(self._run([str(good)]), 0)

            bad = tmp / "bad.json"
            bad_payload = v1_payload()
            bad_payload["surface"] = {"op": "unknown"}
            bad.write_text(json.dumps(bad_payload), encoding="utf-8")
            self.assertEqual(self._run([str(bad)]), 1)

            broken = tmp / "broken.json"
            broken.write_text("{not json", encoding="utf-8")
            self.assertEqual(self._run([str(broken)]), 2)

            self.assertEqual(self._run([str(tmp / "missing.json")]), 2)


class CombinatorSiblingTests(unittest.TestCase):
    def test_oneof_evaluates_sibling_constraints(self) -> None:
        schema = {
            "oneOf": [{"required": ["a"]}, {"required": ["b"]}],
            "type": "object",
            "required": ["kind"],
            "properties": {"kind": {"const": "ok"}},
        }
        self.assertEqual(validator.validate_schema({"a": 1, "kind": "ok"}, schema), [])
        errors_missing_req = validator.validate_schema({"a": 1}, schema)
        self.assertTrue(any("missing required field `kind`" in e for e in errors_missing_req))
        errors_bad_const = validator.validate_schema({"a": 1, "kind": "bad"}, schema)
        self.assertTrue(any("expected const 'ok'" in e for e in errors_bad_const))

    def test_anyof_evaluates_sibling_constraints(self) -> None:
        schema = {
            "anyOf": [{"minimum": 0}, {"minimum": 10}],
            "type": "integer",
            "enum": [2, 12],
        }
        self.assertEqual(validator.validate_schema(2, schema), [])
        errors = validator.validate_schema(3, schema)
        self.assertTrue(any("not in enum" in e for e in errors))

    def test_allof_evaluates_sibling_constraints(self) -> None:
        schema = {
            "allOf": [{"required": ["a"]}, {"type": "object"}],
            "required": ["b"],
            "properties": {"b": {"const": True}},
        }
        self.assertEqual(validator.validate_schema({"a": 1, "b": True}, schema), [])
        errors_missing = validator.validate_schema({"a": 1}, schema)
        self.assertTrue(any("missing required field `b`" in e for e in errors_missing))
        errors_bad_prop = validator.validate_schema({"a": 1, "b": False}, schema)
        self.assertTrue(any("expected const True" in e for e in errors_bad_prop))

    def test_not_evaluates_sibling_constraints(self) -> None:
        schema = {
            "not": {"const": "forbidden"},
            "type": "string",
            "enum": ["allowed", "also_ok"],
        }
        self.assertEqual(validator.validate_schema("allowed", schema), [])
        errors_forbidden = validator.validate_schema("forbidden", schema)
        self.assertTrue(any("must not match forbidden schema" in e for e in errors_forbidden))
        self.assertTrue(any("not in enum" in e for e in errors_forbidden))
        errors_enum = validator.validate_schema("other", schema)
        self.assertTrue(any("not in enum" in e for e in errors_enum))
        errors_type = validator.validate_schema(123, schema)
        self.assertTrue(any("expected type string" in e for e in errors_type))


if __name__ == "__main__":
    unittest.main()
