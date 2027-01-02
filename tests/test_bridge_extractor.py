"""Offline tests for the `fmx-lean-v2` functional extractor (`bridge/fmx_to_lean.py`)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent


def load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


extractor = load_module("fmx_to_lean", ROOT / "bridge" / "fmx_to_lean.py")


SAMPLE_FMX = """
module sample;
pub enum Color { Red, Green }
pub frozen struct Pair { a: u32, b: u8 }
@no_recursion
export "C" fn add_checked(a: u32, b: u32) -> u32 where requires(a <= 10), ensures(result >= 0) {
    var out: u32 = 0;
    if !@checked_mul.[u32](a, b, inout out) {
        return 0;
    }
    return out;
}
@no_recursion
export "C" fn bump(x: Pair) -> u32 {
    let len: u32 = x.a;
    return len;
}
"""


class ParsingTests(unittest.TestCase):
    def test_strip_comments_removes_line_comments(self) -> None:
        src = "pub enum E { A } // pub enum Hidden { B }\npub enum F { C }\n"
        cleaned = extractor.strip_comments(src)
        self.assertNotIn("Hidden", cleaned)
        self.assertIn("pub enum F", cleaned)

    def test_parse_enums_and_structs(self) -> None:
        self.assertEqual(
            extractor.parse_enums(SAMPLE_FMX),
            [("Color", ["Red", "Green"])],
        )
        self.assertEqual(
            extractor.parse_structs(SAMPLE_FMX),
            [("Pair", [("a", "u32"), ("b", "u8")])],
        )

    def test_parse_functions_extracts_params_return_body(self) -> None:
        fns = extractor.parse_functions(extractor.strip_comments(SAMPLE_FMX))
        names = [name for name, _, _, _ in fns]
        self.assertEqual(names, ["add_checked", "bump"])
        name, params, ret_type, body = fns[0]
        self.assertEqual(name, "add_checked")
        self.assertEqual(params, [("a", "u32"), ("b", "u32")])
        self.assertEqual(ret_type, "u32")
        self.assertIn("@checked_mul", body)
        self.assertIn("inout out", fns[0][3])

    def test_fmx_type_to_lean_mapping(self) -> None:
        self.assertEqual(extractor.fmx_type_to_lean("u32"), "UInt32")
        self.assertEqual(extractor.fmx_type_to_lean("u64"), "UInt64")
        self.assertEqual(extractor.fmx_type_to_lean("u8"), "UInt8")
        self.assertEqual(extractor.fmx_type_to_lean("[u32]"), "Array UInt32")
        self.assertEqual(extractor.fmx_type_to_lean("[u8]"), "Array UInt8")
        self.assertEqual(extractor.fmx_type_to_lean("CapError"), "CapError")

    def test_fmx_expr_to_lean_translations(self) -> None:
        self.assertEqual(extractor.fmx_expr_to_lean("slots.len as u32"), "(UInt32.ofNat slots.size)")
        self.assertEqual(extractor.fmx_expr_to_lean("slots[i]"), "(slots.getD (i).toNat 0)")
        self.assertEqual(
            extractor.fmx_expr_to_lean("cap_attenuate(a, b)"),
            "(cap_attenuate a b)",
        )
        self.assertIn("&&&", extractor.fmx_expr_to_lean("a & b"))

    def test_split_top_stmts_keeps_braces_and_semicolons(self) -> None:
        stmts = extractor.split_top_stmts("if c { a(); b(); } return x;")
        self.assertEqual(len(stmts), 2)
        self.assertTrue(stmts[0].startswith("if c"))
        self.assertEqual(stmts[1], "return x")

    def test_translate_block_checked_op_and_unsupported(self) -> None:
        stmts = extractor.split_top_stmts(
            "var out: u32 = 0; "
            "if !@checked_mul.[u32](a, b, inout out) { return 0; } "
            "return out;"
        )
        lean = extractor.translate_block_to_lean(stmts, indent=0)
        self.assertIn("match checkedMulU32 (a) (b) with", lean)
        self.assertIn("| none =>", lean)
        self.assertIn("| some out =>", lean)
        with self.assertRaises(ValueError):
            extractor.translate_block_to_lean(["while true { return 0; }"])

    def test_generate_extracted_block_for_reference_kernel(self) -> None:
        block = extractor.generate_extracted_block(ROOT / "bridge" / "cap_kernel.fmx")
        self.assertIn("inductive CapError where", block)
        self.assertIn("structure CapCheckResult where", block)
        self.assertIn("def cap_table_verify", block)
        self.assertIn("def cap_attenuate", block)
        self.assertIn("checkedAddU32", block)

    def test_match_valid_single_variant_arms(self) -> None:
        stmts = extractor.split_top_stmts(
            "match x { A.One => { return 1; }, A.Two => { return 2; }, _ => {} } return 0;"
        )
        lean = extractor.translate_block_to_lean(stmts, indent=0)
        self.assertEqual(
            lean,
            "match x with\n"
            "| A.One =>\n"
            "    1\n"
            "| A.Two =>\n"
            "    2\n"
            "| _ =>\n"
            "    0",
        )

    def test_match_rejects_or_pattern(self) -> None:
        with self.assertRaises(ValueError):
            extractor.translate_block_to_lean(
                ["match x { A.One => { return 1; }, A.Two | A.Three => { return 2; } }"]
            )

    def test_match_supports_nested_braces_in_arm_body(self) -> None:
        stmts = extractor.split_top_stmts(
            "match x { "
            "A.One => { if c { return 1; } return 2; }, "
            "A.Two => { match y { B.X => { return 3; }, B.Y => { return 4; } } }, "
            "_ => { return 0; } "
            "}"
        )
        lean = extractor.translate_block_to_lean(stmts, indent=0)
        self.assertEqual(
            lean,
            "match x with\n"
            "| A.One =>\n"
            "    if c then\n"
            "      1\n"
            "    else\n"
            "      2\n"
            "| A.Two =>\n"
            "    match y with\n"
            "    | B.X =>\n"
            "        3\n"
            "    | B.Y =>\n"
            "        4\n"
            "| _ =>\n"
            "    0",
        )

    def test_match_rejects_unmatched_nested_brace_and_trailing_garbage(self) -> None:
        for stmt in (
            "match x { A.One => { if c { return 1; } }",
            "match x { A.One => { if c { return 1; } } } }",
            "match x { A.One => { return 1; } trailing }",
            "match x { A.One => { return 1; } } }",
            "match x { A.One => { return 1; }",
        ):
            with self.subTest(stmt=stmt), self.assertRaises(ValueError):
                extractor.translate_block_to_lean([stmt])

    def test_match_rejects_empty_block(self) -> None:
        with self.assertRaises(ValueError):
            extractor.translate_block_to_lean(["match x {}"])

    def test_match_rejects_unsupported_patterns(self) -> None:
        for stmt in (
            "match x { 1 => { return 1; } }",
            "match x { Some(x) => { return x; } }",
            "match x { => { return 1; } }",
            "match x { A.One if c => { return 1; } }",
        ):
            with self.subTest(stmt=stmt), self.assertRaises(ValueError):
                extractor.translate_block_to_lean([stmt])


class CliTests(unittest.TestCase):
    def _run_main(self, argv: list[str]) -> tuple[int, str, str]:
        stdout = io.StringIO()
        stderr = io.StringIO()
        with (
            mock.patch.object(sys, "argv", ["fmx_to_lean.py", *argv]),
            contextlib.redirect_stdout(stdout),
            contextlib.redirect_stderr(stderr),
        ):
            code = extractor.main()
        return code, stdout.getvalue(), stderr.getvalue()

    def test_check_accepts_synced_target_and_rejects_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            target = tmp / "Target.lean"
            extracted = extractor.generate_extracted_block(ROOT / "bridge" / "cap_kernel.fmx")
            target.write_text(
                "import Init\n\n"
                f"{extractor.BEGIN_MARKER}\n\n{extracted}\n{extractor.END_MARKER}\n\n"
                "theorem ok : True := trivial\n",
                encoding="utf-8",
            )
            code, stdout, _ = self._run_main(
                [
                    str(ROOT / "bridge" / "cap_kernel.fmx"),
                    "--check",
                    str(target),
                ]
            )
            self.assertEqual(code, 0)
            self.assertIn("[PASS]", stdout)

            drifted = target.read_text(encoding="utf-8").replace(
                "def cap_attenuate", "def cap_attenuate_broken"
            )
            target.write_text(drifted, encoding="utf-8")
            code, _, stderr = self._run_main(
                [
                    str(ROOT / "bridge" / "cap_kernel.fmx"),
                    "--check",
                    str(target),
                ]
            )
            self.assertEqual(code, 1)
            self.assertIn("drifted", stderr)

    def test_check_requires_markers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "NoMarkers.lean"
            target.write_text("def x := 1\n", encoding="utf-8")
            code, _, stderr = self._run_main(
                [
                    str(ROOT / "bridge" / "cap_kernel.fmx"),
                    "--check",
                    str(target),
                ]
            )
            self.assertEqual(code, 2)
            self.assertIn("missing", stderr)

    def test_sync_updates_target_then_check_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "Target.lean"
            target.write_text(
                f"{extractor.BEGIN_MARKER}\nold\n{extractor.END_MARKER}\n",
                encoding="utf-8",
            )
            code, stdout, _ = self._run_main(
                [
                    str(ROOT / "bridge" / "cap_kernel.fmx"),
                    "--sync",
                    str(target),
                ]
            )
            self.assertEqual(code, 0)
            self.assertIn("[SYNC]", stdout)
            code, _, _ = self._run_main(
                [
                    str(ROOT / "bridge" / "cap_kernel.fmx"),
                    "--check",
                    str(target),
                ]
            )
            self.assertEqual(code, 0)

    def test_invalid_fermix_input_raises(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            source = Path(td) / "bad.fmx"
            source.write_text(
                'export "C" fn bad(x: u32) -> u32 { while x { return 1; } return 0; }\n',
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                extractor.generate_extracted_block(source)


if __name__ == "__main__":
    unittest.main()
