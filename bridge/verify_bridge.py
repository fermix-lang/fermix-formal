#!/usr/bin/env python3
"""
End-to-end verification gate for the fmx-lean-v2 implementation-to-formal bridge:
  1. Verifies `FermixFormal/CapKernelBridge.lean` extracted definitions are 1:1 synced
     with `bridge/cap_kernel.fmx`.
  2. Runs the 20,000-vector adversarial Lean 4 executable oracle against the extracted
     `FermixFormal.CapKernelBridge` model and asserts the golden FNV-1a digest and
     7-bucket error histogram.
  3. Optionally (when `--fermix1` is supplied), compiles `bridge/cap_kernel.fmx` to
     freestanding C99 via `fermix1` + `gcc -O2` and verifies 20,000/20,000 bit-for-bit
     equality between the compiled C99 binary and the Lean 4 extracted model.
"""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPECTED_DIGEST = "hash=0x44e273f8fb5dd21c counts=[172,4166,430,430,11260,1372,2170]"

LEAN_ORACLE_DRIVER = r"""
import FermixFormal.CapKernelBridge

open FermixFormal.CapKernelBridge

def nextRng (x : UInt32) : UInt32 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 17)
  let x := x ^^^ (x <<< 5)
  x

def fnvMix (h : UInt64) (v : UInt32) : UInt64 :=
  (h ^^^ v.toUInt64) * 1099511628211

def main : IO Unit := do
  let mut obj_gens : Array UInt32 := #[]
  for i in [:8] do
    obj_gens := obj_gens.push (UInt32.ofNat (i % 3 + 1))

  let mut slots : Array UInt32 := #[]
  for s in [:16] do
    slots := slots.push (if s % 5 == 0 then 0 else 1)
    slots := slots.push (UInt32.ofNat (s % 9))
    slots := slots.push (UInt32.ofNat ((s * 3 + 1) &&& 0xF))
    slots := slots.push (UInt32.ofNat ((s % 4) + 1))

  let mut rng : UInt32 := 0x12345678
  let mut hash : UInt64 := 14695981039346656037
  let mut counts : Array UInt32 := #[0, 0, 0, 0, 0, 0, 0]

  for i in [:10000] do
    rng := nextRng rng; let r1 := rng
    rng := nextRng rng; let r2 := rng
    rng := nextRng rng; let r3 := rng

    let slot_idx : UInt32 :=
      if i % 17 == 0 then 0x40000000 + (r1 &&& 0xFF)
      else if i % 19 == 0 then 0x3FFFFFFF
      else if i % 13 == 0 then 16 + (r1 &&& 0xF)
      else r1 &&& 0xF

    let hgen : UInt32 := r2 % 5
    let req  : UInt32 := r3 &&& 0x1F

    let v := cap_table_verify slots obj_gens slot_idx hgen req
    let vi := v.err.toNat
    counts := counts.set! vi (counts[vi]! + 1)
    hash := fnvMix hash (UInt32.ofNat vi)
    hash := fnvMix hash v.obj_id
    hash := fnvMix hash v.effective_rights

    let d := cap_validate_derive slots obj_gens slot_idx hgen req
    let di := d.err.toNat
    counts := counts.set! di (counts[di]! + 1)
    hash := fnvMix hash (UInt32.ofNat di)
    hash := fnvMix hash d.obj_id
    hash := fnvMix hash d.effective_rights

  let hex := Nat.toDigits 16 hash.toNat
  let pad := String.ofList (List.replicate (16 - hex.length) '0' ++ hex)
  IO.println s!"hash=0x{pad} counts=[{counts[0]!},{counts[1]!},{counts[2]!},{counts[3]!},{counts[4]!},{counts[5]!},{counts[6]!}]"
"""

C_ORACLE_DRIVER = r"""
#include <stdint.h>
#include <stdio.h>
#include "cap_kernel_c99.h"

static uint32_t next_rng(uint32_t *state) {
    uint32_t x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    return x;
}

static uint64_t fnv_mix(uint64_t h, uint32_t v) {
    h ^= (uint64_t)v;
    h *= 1099511628211ULL;
    return h;
}

int main(void) {
    uint32_t slots[16 * 4];
    uint32_t obj_gens[8];
    uint32_t rng = 0x12345678u;

    for (int i = 0; i < 8; i++) {
        obj_gens[i] = (uint32_t)(i % 3 + 1);
    }
    for (int s = 0; s < 16; s++) {
        slots[s * 4 + 0] = (s % 5 == 0) ? 0u : 1u;
        slots[s * 4 + 1] = (uint32_t)(s % 9);
        slots[s * 4 + 2] = (uint32_t)((s * 3u + 1u) & 0xFu);
        slots[s * 4 + 3] = (uint32_t)((s % 4) + 1u);
    }

    uint64_t hash = 14695981039346656037ULL;
    uint32_t counts[7] = {0};

    for (int i = 0; i < 10000; i++) {
        uint32_t r1 = next_rng(&rng);
        uint32_t r2 = next_rng(&rng);
        uint32_t r3 = next_rng(&rng);

        uint32_t slot_idx;
        if (i % 17 == 0)      slot_idx = 0x40000000u + (r1 & 0xFFu);
        else if (i % 19 == 0) slot_idx = 0x3FFFFFFFu;
        else if (i % 13 == 0) slot_idx = 16u + (r1 & 0xFu);
        else                  slot_idx = r1 & 0xFu;

        uint32_t hgen = (r2 % 5u);
        uint32_t req  = (r3 & 0x1Fu);

        CapCheckResult v = cap_table_verify(slots, 64, obj_gens, 8, slot_idx, hgen, req);
        counts[(int)v.err]++;
        hash = fnv_mix(hash, (uint32_t)v.err);
        hash = fnv_mix(hash, v.obj_id);
        hash = fnv_mix(hash, v.effective_rights);

        CapCheckResult d = cap_validate_derive(slots, 64, obj_gens, 8, slot_idx, hgen, req);
        counts[(int)d.err]++;
        hash = fnv_mix(hash, (uint32_t)d.err);
        hash = fnv_mix(hash, d.obj_id);
        hash = fnv_mix(hash, d.effective_rights);
    }

    printf("hash=0x%016llx counts=[%u,%u,%u,%u,%u,%u,%u]\n",
           (unsigned long long)hash,
           counts[0], counts[1], counts[2], counts[3], counts[4], counts[5], counts[6]);
    return 0;
}
"""


def run(cmd, cwd=ROOT) -> str:
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=False)
    if res.returncode != 0:
        print(f"COMMAND FAILED: {' '.join(map(str, cmd))}", file=sys.stderr)
        print(res.stdout, file=sys.stderr)
        print(res.stderr, file=sys.stderr)
        raise SystemExit(res.returncode)
    return res.stdout.strip()


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify fmx-lean-v2 implementation-to-formal bridge.")
    ap.add_argument("--fermix1", type=Path, default=None, help="Optional fermix1 binary for live C99 differential check")
    ap.add_argument("--cc", default="gcc", help="C compiler for live C99 differential check")
    args = ap.parse_args()

    # 1. Extraction 1:1 sync check
    out = run([
        sys.executable,
        str(ROOT / "bridge" / "fmx_to_lean.py"),
        str(ROOT / "bridge" / "cap_kernel.fmx"),
        "--check",
        str(ROOT / "FermixFormal" / "CapKernelBridge.lean"),
    ])
    print(out)

    with tempfile.TemporaryDirectory(prefix="fmx_bridge_") as td_str:
        td = Path(td_str)

        # 2. Lean 4 20,000-vector executable oracle
        lean_drv = td / "oracle.lean"
        lean_drv.write_text(LEAN_ORACLE_DRIVER, encoding="utf-8")
        lean_digest = run(["lake", "env", "lean", "--run", str(lean_drv)])
        if lean_digest != EXPECTED_DIGEST:
            print(f"ERROR: Lean 4 oracle digest mismatch: {lean_digest} != {EXPECTED_DIGEST}", file=sys.stderr)
            return 1
        print(f"[PASS] Lean 4 20,000-vector oracle: {lean_digest}")

        # 3. Optional live C99 binary differential oracle
        if args.fermix1 is not None:
            prefix = td / "cap_kernel_c99"
            run([
                str(args.fermix1),
                "emit",
                "--lib",
                "--profile=freestanding",
                "--c-std=c99",
                str(ROOT / "bridge" / "cap_kernel.fmx"),
                str(prefix),
            ])
            c_drv = td / "oracle.c"
            c_drv.write_text(C_ORACLE_DRIVER, encoding="utf-8")
            c_bin = td / "oracle_c"
            run([
                args.cc,
                "-std=c99",
                "-O2",
                f"-I{td}",
                str(c_drv),
                str(td / "cap_kernel_c99.c"),
                "-o",
                str(c_bin),
            ])
            c_digest = run([str(c_bin)])
            if c_digest != lean_digest:
                print(f"ERROR: C99 vs Lean 4 differential mismatch: {c_digest} != {lean_digest}", file=sys.stderr)
                return 1
            print(f"[PASS] C99 vs Lean 4 20,000-vector differential oracle BIT-FOR-BIT IDENTICAL: {c_digest}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
