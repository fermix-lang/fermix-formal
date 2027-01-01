"""Contract tests for fail-closed ABI constant parsing in scripts/verify_ir_contract_sync.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_ir_contract_sync as sync_gate

_VALID_C_HEADER = """\
#define FMX_ABI_OK 0
#define FMX_ABI_ERR_NULL (-1)
#define FMX_ABI_INCOMPAT_REQUIRES_SIMD ((uint32_t)(1u << 16))
typedef struct FmxExtHeader {
    uint32_t magic;
    uint32_t ext_id;
    uint32_t ext_bytes;
    uint32_t flags;
    const struct FmxExtHeader *next;
} FmxExtHeader;
"""

_VALID_LEAN_ABI = """\
def FMX_ABI_OK : Int := 0
def FMX_ABI_ERR_NULL : Int := -1
def FMX_ABI_INCOMPAT_REQUIRES_SIMD : UInt32 := 0x10000
structure FmxExtHeader where
  magic : UInt32
  ext_id : UInt32
  ext_bytes : UInt32
  flags : UInt32
  next : Option Nat
"""


def _write_abi_fixture(root: Path, c_text: str, lean_text: str) -> tuple[Path, Path]:
    fermix_root = root / "fermix"
    formal_root = root / "formal"
    (fermix_root / "runtime").mkdir(parents=True)
    (formal_root / "FermixFormal").mkdir(parents=True)
    (fermix_root / "runtime" / "fermix_abi.h").write_text(c_text, encoding="utf-8")
    (formal_root / "FermixFormal" / "ResilientABI.lean").write_text(lean_text, encoding="utf-8")
    return fermix_root, formal_root


class TestAbiSyncParseFailClosed(unittest.TestCase):
    def test_valid_matching_tracked_constants_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            fermix_root, formal_root = _write_abi_fixture(
                Path(tmpdir), _VALID_C_HEADER, _VALID_LEAN_ABI
            )
            self.assertEqual(sync_gate.check_fermix_abi_sync(fermix_root, formal_root), [])

    def test_unparseable_tracked_c_macro_fails_closed(self) -> None:
        c_text = _VALID_C_HEADER + "#define FMX_ABI_ERR_BAD (FMX_ABI_ERR_OK - 1)\n"
        with tempfile.TemporaryDirectory() as tmpdir:
            fermix_root, formal_root = _write_abi_fixture(
                Path(tmpdir), c_text, _VALID_LEAN_ABI
            )
            errors = sync_gate.check_fermix_abi_sync(fermix_root, formal_root)
            self.assertTrue(
                any("unparseable tracked C ABI constant FMX_ABI_ERR_BAD" in e for e in errors),
                msg=f"expected unparseable C error mentioning FMX_ABI_ERR_BAD, got {errors!r}",
            )

    def test_unparseable_tracked_lean_def_type_fails_closed(self) -> None:
        lean_text = _VALID_LEAN_ABI + "def FMX_ABI_ERR_BAD : UInt64 := 1\n"
        with tempfile.TemporaryDirectory() as tmpdir:
            fermix_root, formal_root = _write_abi_fixture(
                Path(tmpdir), _VALID_C_HEADER, lean_text
            )
            errors = sync_gate.check_fermix_abi_sync(fermix_root, formal_root)
            self.assertTrue(
                any("unparseable tracked Lean ABI constant FMX_ABI_ERR_BAD" in e for e in errors),
                msg=f"expected unparseable Lean error mentioning FMX_ABI_ERR_BAD, got {errors!r}",
            )

    def test_unparseable_tracked_lean_def_expr_fails_closed(self) -> None:
        lean_text = _VALID_LEAN_ABI + "def FMX_ABI_ERR_BAD : Int := -1 - 1\n"
        with tempfile.TemporaryDirectory() as tmpdir:
            fermix_root, formal_root = _write_abi_fixture(
                Path(tmpdir), _VALID_C_HEADER, lean_text
            )
            errors = sync_gate.check_fermix_abi_sync(fermix_root, formal_root)
            self.assertTrue(
                any("unparseable tracked Lean ABI constant FMX_ABI_ERR_BAD" in e for e in errors),
                msg=f"expected unparseable Lean error mentioning FMX_ABI_ERR_BAD, got {errors!r}",
            )

    def test_untracked_macros_and_function_like_macros_ignored(self) -> None:
        c_text = (
            _VALID_C_HEADER
            + "#define SOME_HELPER (1 + 2 + foo)\n"
            + "#define FMX_ABI_ERR_HELPER(x) ((x) - 1)\n"
        )
        lean_text = _VALID_LEAN_ABI + "def HELPER_CONST : UInt64 := 42\n"
        with tempfile.TemporaryDirectory() as tmpdir:
            fermix_root, formal_root = _write_abi_fixture(Path(tmpdir), c_text, lean_text)
            self.assertEqual(sync_gate.check_fermix_abi_sync(fermix_root, formal_root), [])

    def test_backward_compatible_extractors_return_parsed_dicts(self) -> None:
        c_consts = sync_gate.extract_c_abi_constants(
            _VALID_C_HEADER + "#define FMX_ABI_ERR_BAD (FMX_ABI_ERR_OK - 1)\n"
        )
        self.assertEqual(c_consts["FMX_ABI_OK"], 0)
        self.assertEqual(c_consts["FMX_ABI_ERR_NULL"], -1)
        self.assertNotIn("FMX_ABI_ERR_BAD", c_consts)

        lean_consts = sync_gate.extract_lean_abi_constants(
            _VALID_LEAN_ABI + "def FMX_ABI_ERR_BAD : UInt64 := 1\n"
        )
        self.assertEqual(lean_consts["FMX_ABI_OK"], 0)
        self.assertEqual(lean_consts["FMX_ABI_ERR_NULL"], -1)
        self.assertNotIn("FMX_ABI_ERR_BAD", lean_consts)


if __name__ == "__main__":
    unittest.main()
