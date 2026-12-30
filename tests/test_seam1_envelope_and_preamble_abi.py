"""Unit and cross-CLI tests for Seam 1 (`FMX-ENV-V1`) and `FMX_PREAMBLE_ABI` v1 manifests."""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent


def _load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


seam = _load_module("seam1_and_preamble", ROOT / "tools" / "seam1_and_preamble.py")


def _has_lake() -> bool:
    elan_bin = str(Path.home() / ".elan" / "bin")
    path = f"{elan_bin}:{os.environ.get('PATH', '')}"
    return shutil.which("lake", path=path) is not None


def _run_fmx_tv(*args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return subprocess.run(
        ["lake", "exe", "fmx-tv", *args],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


class WireEnvelopeTests(unittest.TestCase):
    SAMPLE_ABI = 0x1A2B3C4D
    SAMPLE_PAYLOAD = b"type[0]\n"

    def test_valid_roundtrip(self) -> None:
        buf = seam.emit_wire_envelope(self.SAMPLE_ABI, self.SAMPLE_PAYLOAD)
        ve = seam.validate_wire_envelope(buf)
        self.assertEqual(ve.schema, "fcore_v2_hir_cfg")
        self.assertEqual(ve.ir_ver, 2)
        self.assertEqual(ve.abi_hash, self.SAMPLE_ABI)
        self.assertTrue(ve.hir_cfg_lowered)
        self.assertEqual(ve.payload_len, len(self.SAMPLE_PAYLOAD))
        self.assertEqual(ve.payload, self.SAMPLE_PAYLOAD)
        self.assertEqual(ve.checksum, seam.fnv1a_32(self.SAMPLE_PAYLOAD))

    def test_empty_payload_roundtrip(self) -> None:
        buf = seam.emit_wire_envelope(self.SAMPLE_ABI, b"")
        ve = seam.validate_wire_envelope(buf)
        self.assertEqual(ve.payload_len, 0)
        self.assertEqual(ve.checksum, seam.FNV1A_32_OFFSET)

    def test_rejects_bad_magic_leading_comment_and_truncation(self) -> None:
        ok = seam.emit_wire_envelope(self.SAMPLE_ABI, self.SAMPLE_PAYLOAD)
        cases = [
            ("bad_magic", ok.replace(b"FMX-ENV-V1", b"FMX-ENV-V0", 1), 7),
            ("leading_comment", b"; leading\n" + ok, 7),
            ("truncated", ok[:-1], 7),
            ("trailing_byte", ok + b"\n", 7),
            ("upper_hex_csum", b"; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811C9DC5\n", 7),
            ("short_abi", b"; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1234 hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n", 7),
        ]
        for label, bad_buf, expected_code in cases:
            with self.subTest(case=label):
                with self.assertRaises(seam.WireEnvelopeError) as ctx:
                    seam.validate_wire_envelope(bad_buf)
                self.assertEqual(ctx.exception.code, expected_code)

    def test_rejects_schema_version_checksum_and_bypass(self) -> None:
        ok = seam.emit_wire_envelope(self.SAMPLE_ABI, self.SAMPLE_PAYLOAD)
        bad_payload = ok[:-1] + b"\x0b"
        cases = [
            ("wrong_schema", b"; FMX-ENV-V1 schema=fcore_v1 ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n", 5),
            ("wrong_ver", b"; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=1 abi_hash=1a2b3c4d hir_cfg_lowered=1 payload_len=0 checksum=811c9dc5\n", 5),
            ("flipped_payload", bad_payload, 8),
            ("bypass_flag", b"; FMX-ENV-V1 schema=fcore_v2_hir_cfg ir_ver=2 abi_hash=1a2b3c4d hir_cfg_lowered=0 payload_len=0 checksum=811c9dc5\n", 6),
            ("resigned_bypass", seam.emit_wire_envelope(self.SAMPLE_ABI, b"; hir_cfg_bypass=1\n" + self.SAMPLE_PAYLOAD), 6),
            ("resigned_boundary_bypass", seam.emit_wire_envelope(self.SAMPLE_ABI, b"  ; lowering_boundary=bypass\n" + self.SAMPLE_PAYLOAD), 6),
        ]
        for label, bad_buf, expected_code in cases:
            with self.subTest(case=label):
                with self.assertRaises(seam.WireEnvelopeError) as ctx:
                    seam.validate_wire_envelope(bad_buf)
                self.assertEqual(ctx.exception.code, expected_code)


class PreambleAbiManifestTests(unittest.TestCase):
    def test_reference_manifest_validates(self) -> None:
        m = seam.build_fermix_62fd733_reference_manifest()
        self.assertEqual(seam.validate_preamble_manifest(m, ["f"]), [])
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "manifest.json"
            p.write_text(json.dumps(m.to_json_obj()), encoding="utf-8")
            loaded = seam.load_preamble_manifest_json(p)
            self.assertEqual(loaded, m)

    def test_rejects_schema_version_checksum_and_hostile_entries(self) -> None:
        m = seam.build_fermix_62fd733_reference_manifest()
        bad_schema = seam.PreambleAbiManifest(
            schema="WRONG", version=1, compiler_abi=m.compiler_abi, checksum=m.checksum, macros=m.macros
        )
        self.assertTrue(any("BadSchema" in e for e in seam.validate_preamble_manifest(bad_schema)))

        bad_ver = seam.PreambleAbiManifest(
            schema=m.schema, version=2, compiler_abi=m.compiler_abi, checksum=m.checksum, macros=m.macros
        )
        self.assertTrue(any("BadVersion" in e for e in seam.validate_preamble_manifest(bad_ver)))

        bad_csum = seam.PreambleAbiManifest(
            schema=m.schema, version=1, compiler_abi=m.compiler_abi, checksum="deadbeef", macros=m.macros
        )
        self.assertTrue(any("BadChecksum" in e for e in seam.validate_preamble_manifest(bad_csum)))

        empty_macros = seam.PreambleAbiManifest(
            schema=m.schema, version=1, compiler_abi=m.compiler_abi, checksum="00000000", macros=()
        )
        self.assertTrue(any("Empty" in e for e in seam.validate_preamble_manifest(empty_macros)))

        hostile = seam.mk_preamble_manifest(
            "1.0.0-beta.2",
            [seam.PreambleMacroEntry(name="fermix_trap_code", rhs=(("ident", "x"),))],
        )
        self.assertTrue(any("forbiddenCDefine" in e for e in seam.validate_preamble_manifest(hostile)))

        audited_collision = seam.mk_preamble_manifest(
            "1.0.0-beta.2",
            [seam.PreambleMacroEntry(name="fmx_hot", rhs=(("ident", "x"),))],
        )
        self.assertTrue(
            any("forbiddenCDefine" in e for e in seam.validate_preamble_manifest(audited_collision, ["hot"]))
        )

    def test_rejects_duplicate_macro_names(self) -> None:
        distinct = seam.mk_preamble_manifest(
            "1.0.0-beta.2",
            [
                seam.PreambleMacroEntry(name="FMX_MACRO_A", rhs=(("ident", "a"),)),
                seam.PreambleMacroEntry(name="FMX_MACRO_B", rhs=(("ident", "b"),)),
            ],
        )
        self.assertEqual(seam.validate_preamble_manifest(distinct), [])

        dup = seam.mk_preamble_manifest(
            "1.0.0-beta.2",
            [
                seam.PreambleMacroEntry(name="FMX_MACRO_A", rhs=(("ident", "a"),)),
                seam.PreambleMacroEntry(name="FMX_MACRO_B", rhs=(("ident", "b"),)),
                seam.PreambleMacroEntry(name="FMX_MACRO_A", rhs=(("ident", "c"),)),
            ],
        )
        errs = seam.validate_preamble_manifest(dup)
        self.assertEqual(errs, ["preambleManifestDuplicateMacro: 'FMX_MACRO_A'"])

    @unittest.skipUnless(_has_lake(), "requires Lean/lake toolchain")
    def test_fmx_tv_cli_consumes_manifest_fail_closed(self) -> None:
        m = seam.build_fermix_62fd733_reference_manifest()
        fmx_src = (
            "@flatten\n"
            "fn f(in w: S, inout o: S, e: U) {\n"
            "if 17<=e { return 1; }\n"
            "return 0;\n"
            "}\n"
        )
        clean_c = (
            "#define FMX_LINK_NAME(sym) __asm__(sym)\n"
            "#define FMX_TRAP(code) do { fermix_trap_code((uint32_t)(code)); for (;;) {} } while (0)\n"
            '#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n'
            "int f(int w, int o, int e) {\n"
            "if (17<=e) { memcpy(o,w,e); return 1; }\n"
            "return 0;\n"
            "}\n"
        )
        trap_body_c = (
            "#define FMX_TRAP(code) do { fermix_trap_code((uint32_t)(code)); for (;;) {} } while (0)\n"
            '#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n'
            "int f(int w, int o, int e) {\n"
            'if (17<=e) { FMX_TRAP_MSG(1, "boom"); return 1; }\n'
            "return 0;\n"
            "}\n"
        )
        witness = {
            "schema": "fmx-tv-v3",
            "kind": "source-cross-check",
            "source": "subslice_ok.fmx",
            "functions": [
                {
                    "name": "f",
                    "flattenAnnotated": True,
                    "paramModes": ["in", "inout", "byVal"],
                    "guardCount": 1,
                    "deferCount": 0,
                    "returnCount": 2,
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            fmx_p = tmp / "in.fmx"
            c_ok_p = tmp / "ok.c"
            c_trap_p = tmp / "trap.c"
            w_p = tmp / "w.json"
            m_ok_p = tmp / "manifest_ok.json"
            m_bad_p = tmp / "manifest_bad.json"

            fmx_p.write_text(fmx_src, encoding="utf-8")
            c_ok_p.write_text(clean_c, encoding="utf-8")
            c_trap_p.write_text(trap_body_c, encoding="utf-8")
            w_p.write_text(json.dumps(witness), encoding="utf-8")
            m_ok_p.write_text(json.dumps(m.to_json_obj()), encoding="utf-8")
            bad_obj = m.to_json_obj()
            bad_obj["checksum"] = "deadbeef"
            m_bad_p.write_text(json.dumps(bad_obj), encoding="utf-8")

            p_ok = _run_fmx_tv(
                "--source", str(fmx_p), "--c-out", str(c_ok_p), "--preamble-manifest", str(m_ok_p), str(w_p)
            )
            self.assertEqual(p_ok.returncode, 0, msg=f"{p_ok.stdout}\n{p_ok.stderr}")
            self.assertEqual(json.loads(p_ok.stdout)["status"], "PASS")

            p_bad_m = _run_fmx_tv(
                "--source", str(fmx_p), "--c-out", str(c_ok_p), "--preamble-manifest", str(m_bad_p), str(w_p)
            )
            self.assertEqual(p_bad_m.returncode, 1)
            self.assertEqual(
                json.loads(p_bad_m.stdout)["failure"]["reason"], "preambleManifestBadChecksum"
            )

            p_trap = _run_fmx_tv(
                "--source", str(fmx_p), "--c-out", str(c_trap_p), "--preamble-manifest", str(m_ok_p), str(w_p)
            )
            self.assertEqual(p_trap.returncode, 1)
            verdict_trap = json.loads(p_trap.stdout)
            self.assertEqual(verdict_trap["failure"]["reason"], "forbiddenTrapInCBody")
            self.assertEqual(verdict_trap["failure"]["ident"], "FMX_TRAP_MSG")


if __name__ == "__main__":
    unittest.main()
