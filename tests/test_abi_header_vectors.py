"""Tests for `fmx-tv --emit-abi-v1-header-vectors` SSOT parity."""

from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class AbiV1HeaderVectorsTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "lake not installed in lightweight guards job")
    def test_emit_abi_v1_header_vectors_exact_ssot(self) -> None:
        proc = subprocess.run(
            ["lake", "exe", "fmx-tv", "--emit-abi-v1-header-vectors"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        data = json.loads(proc.stdout)
        self.assertEqual(data["schema"], "fmx-abi-v1-header-vectors-v1")
        self.assertEqual(data["abi_header"]["magic"], 0x464D5831)
        self.assertEqual(data["abi_header"]["major"], 1)
        self.assertEqual(data["abi_header"]["bytes"], 16)
        self.assertEqual(data["abi_header"]["compat_mask"], 0x0000FFFF)
        self.assertEqual(data["abi_header"]["incompat_mask"], 0xFFFF0000)
        self.assertEqual(data["pwt_header"]["bytes"], 64)
        self.assertEqual(data["pwt_header"]["drop_fn_offset"], 64)
        self.assertEqual(data["closure_vtable_option_b"]["drop_offset"], 16)
        self.assertEqual(data["closure_vtable_option_b"]["lp64_call_offset"], 24)
        self.assertEqual(data["closure_vtable_option_b"]["lp64_bytes"], 32)
        self.assertEqual(data["closure_vtable_option_b"]["ilp32_call_offset"], 20)
        self.assertEqual(data["closure_vtable_option_b"]["ilp32_bytes"], 24)
        self.assertEqual(data["generic_buf_handle"]["bytes"], 24)


if __name__ == "__main__":
    unittest.main()
