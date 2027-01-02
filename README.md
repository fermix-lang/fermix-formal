<h3>English | <a href="README.zh-CN.md">简体中文</a></h3>

# Fermix Formal — Lean 4 Memory Safety Metatheory

> **Note** *(last synced at commit `b0ca336`)*: This repository evolves rapidly; source code is the source of truth.

[![Secret and layout gate](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml)
[![Lean 4 CI](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml)
[![Independent kernel (nanoda)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml)
[![License: Apache-2.0 WITH LLVM-exception OR MulanPSL-2.0](https://img.shields.io/badge/License-Apache--2.0%20WITH%20LLVM--exception%20OR%20MulanPSL--2.0-blue.svg)](LICENSE-MULAN)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25446058.svg)](https://doi.org/10.5281/zenodo.25446058)

Machine-checked **Lean v4.36.0** (zero external dependencies) formalization of memory safety, data-race freedom, and static-contract soundness for [Fermix](https://github.com/fermix-lang/fermix) (`fermix v1.0.0-beta.1`, `ABI 1.0.0-beta.2` / `FMX1`, ADR-01–ADR-13). Proves safety guarantees without `'a` lifetimes and encodes compiler gap witnesses directly into the hardening roadmap ([docs/ROADMAP.md](docs/ROADMAP.md) · [中文](docs/ROADMAP.zh-CN.md)).

Two-layer kernel verification: [Solution.lean](Solution.lean) (entry), [FermixFormalCore.lean](FermixFormalCore.lean) (aggregator), [SpecCheck.lean](SpecCheck.lean) (`rfl`/`exact`/`decide` locks), and [AuditEnv.lean](AuditEnv.lean) (axioms ⊆ `{propext, Quot.sound, Classical.choice}`, zero `unsafe`/`opaque`/`partial`), replayed by `leanchecker` and independent Rust kernel `nanoda` ([.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml)).

## Quick Build & Verify

```bash
git config core.hooksPath .githooks              # enable pre-commit secret/layout guard
python3 scripts/check_no_secrets.py --tree       # secret & root-layout gate
python3 scripts/verify_ssot.py                   # bidirectional SSOT gate
lake build --wfail FermixFormal FermixFormalCore Solution SpecCheck fmx-tv
lake env lean -DwarningAsError=true AuditEnv.lean
lake env leanchecker FermixFormalCore
lake exe fmx-tv --self-test
```

## Module Map (48 modules · 1702 theorems — 1518 public / 184 private helpers · 1457 defs/abbrevs · `AuditEnv.lean` · `Lean v4.36.0` · zero `sorry`)

| Module | Pillar & Key Scope |
| :--- | :--- |
| [FermixFormal/Types.lean](FermixFormal/Types.lean) | Structural `Send` & `Drop` (ADR-01, ADR-12); Gap #4 witness (`fermix` PR #42 / `d72a325`) |
| [FermixFormal/MVS.lean](FermixFormal/MVS.lean) | MVS exclusivity, flow-sensitive `sink`, LIFO `Drop`; Gaps #1 & #2 witnesses (closed PR #42) |
| [FermixFormal/Interval.lean](FermixFormal/Interval.lean) | `BitVec 64` (`-fwrapv`) intervals, checked/saturating ops, Gap #5 witness (Stage-0 PR #37) |
| [FermixFormal/Capabilities.lean](FermixFormal/Capabilities.lean) | Transitive `using(...)`, `raw(S)` confinement, zero-data-race concurrency (ADR-09, ADR-12) |
| [FermixFormal/CapAttenuation.lean](FermixFormal/CapAttenuation.lean) | Monotonic capability attenuation lattice & PQ/hybrid signing gate (`fermix#209`, `FMX1`) |
| [FermixFormal/CapGraph.lean](FermixFormal/CapGraph.lean) | `Quiver.Monotone` / `StrictMono` & capability attenuation DAG soundness |
| [FermixFormal/Projection.lean](FermixFormal/Projection.lean) | Non-escaping `subscript` / `yield` lexical regions (ADR-03) |
| [FermixFormal/Generics.lean](FermixFormal/Generics.lean) | Definition-site generic bound soundness (ADR-02, F3) |
| [FermixFormal/ResilientABI.lean](FermixFormal/ResilientABI.lean) | `"FMX1"` `resilient struct` VWT layout evolution & Phase 0 zero-padding (`fermix#138`) |
| [FermixFormal/PwtMonotonicPrefix.lean](FermixFormal/PwtMonotonicPrefix.lean) | `"FMX1"` monotonic-prefix PWT layout, subtyping & fallback dispatch (`fermix#138` P4) |
| [FermixFormal/ResilientGenericStride.lean](FermixFormal/ResilientGenericStride.lean) | Resilient generic VWT stride alignment, disjoint slots & 3-word handle (`fermix#138` G3) |
| [FermixFormal/EmitLean.lean](FermixFormal/EmitLean.lean) | `fermix1 emit-lean` proof-obligation export contract (`fmx-lean-v1`, F4) |
| [FermixFormal/CapKernelBridge.lean](FermixFormal/CapKernelBridge.lean) | `fmx-lean-v2` bridge (`bridge/cap_kernel.fmx`, `fermix-os#11`, 20k C99 oracle vectors) |
| [FermixFormal/Atomics.lean](FermixFormal/Atomics.lean) | Weak memory orderings (`fermix#32`) & SMP revocation soundness |
| [FermixFormal/Closures.lean](FermixFormal/Closures.lean) | Non-escaping lexical closures & capture exclusivity (`fermix#35` E2) |
| [FermixFormal/OsKernel.lean](FermixFormal/OsKernel.lean) | `fermix-os` kernel subsystems (`vmm.fmx` W^X, `spsc.fmx`, `pmm.fmx`, host bridge) |
| [FermixFormal/PackageDeps.lean](FermixFormal/PackageDeps.lean) | Package dependency DAG acyclicity, 40/64-char SHA pinning & cap confinement |
| [FermixFormal/FCoreBCE.lean](FermixFormal/FCoreBCE.lean) | F-Core bulk-slice bounds, dominated-guard BCE & zero-byte ghost erasure (`fermix#85`, `#93`) |
| [FermixFormal/VerifiedLowering.lean](FermixFormal/VerifiedLowering.lean) | Verified lowering for `defer` / `errdefer`, `@builtin`, `sinkReinit`, loops (`fermix#112`) |
| [FermixFormal/TranslationValidator.lean](FermixFormal/TranslationValidator.lean) | Executable `fmx-tv` validator (`fmx-tv-v1`/`v2` `drop`, `bce`, `cursor-bce`; [TvCli.lean](TvCli.lean)) |
| [FermixFormal/VerifiedDropBceLowering.lean](FermixFormal/VerifiedDropBceLowering.lean) | Automatic `_fmx_drop_<x>` flags, field overwrite drop-before-write & guarded BCE |
| [FermixFormal/DynamicCursorBce.lean](FermixFormal/DynamicCursorBce.lean) | Dynamic cursor-guard BCE & LE/wildcopy intrinsics (`@load_u*_le`, `@copy_*`, `fermix#102`) |
| [FermixFormal/CfgDataflow.lean](FermixFormal/CfgDataflow.lean) | Wave 5 CFG abstract interpretation (`MoveLat`/`InitLat`, `fmx-tv-v3` `cfg`, `fermix#113`) |
| [FermixFormal/CoreIrLowering.lean](FermixFormal/CoreIrLowering.lean) | Wave 5/9 Surface HIR → Core-IR & flattened `CORE_BRANCH` lowering (`fermix#113`, `#124`) |
| [FermixFormal/C23Refinement.lean](FermixFormal/C23Refinement.lean) | Wave 6 Core-IR → restricted C23 `-fwrapv` refinement & UB-freedom (`fermix#113` F2) |
| [FermixFormal/FlattenAudit.lean](FermixFormal/FlattenAudit.lean) | Wave 7 zero-cost abstraction audit (SROA, vectorization, SCEV, `fermix#120` Z1) |
| [FermixFormal/BorrowSlice.lean](FermixFormal/BorrowSlice.lean) | Wave 8/9 `in` borrow, non-escaping `Slice` & triple `N_TRAP(1)` subslice (`fermix#708`) |
| [FermixFormal/SourceCrossCheck.lean](FermixFormal/SourceCrossCheck.lean) | Wave 11 independent `.fmx`/`.c` source cross-checker & lower-bound audit (`#26`) |
| [FermixFormal/BackendTV.lean](FermixFormal/BackendTV.lean) | Experimental native backend TV (`BitVec 64`, regalloc, spill, peepholes, `fermix#121`) |
| [FermixFormal/FCoreV2.lean](FermixFormal/FCoreV2.lean) | F-Core v2 four-table schema, `LAYOUT_OPAQUE_VWT` & `E6002` SIMD ABI (`fermix#167`) |
| [FermixFormal/E2AnfExclusivity.lean](FermixFormal/E2AnfExclusivity.lean) | Suffix `.inout.` / `.sink.` left-to-right ANF desugaring & exclusivity (`fermix#177`) |
| [FermixFormal/SimdVec.lean](FermixFormal/SimdVec.lean) | Radix-agnostic `Simd[T, N]` pow2-chunk + tail lowering & `@cpu_has(Avx2)` (`fermix#167`) |
| [FermixFormal/FCoreV2Lowering.lean](FermixFormal/FCoreV2Lowering.lean) | F-Core v2 → C23/N1 lowering & guarded `vector_size` / `@cpu_has(Avx2)` dispatch |
| [FermixFormal/FCoreV2C23Bridge.lean](FermixFormal/FCoreV2C23Bridge.lean) | F-Core v2 → C23 `-fwrapv` refinement helpers (legacy e2e superseded by `VerifiedPipeline`) |
| [FermixFormal/VerifiedPipeline.lean](FermixFormal/VerifiedPipeline.lean) | Connected end-to-end `PipelineUnit` F-Core v2 → Target → C23 soundness (`#139`) |
| [FermixFormal/FCoreV2PureExprAnf.lean](FermixFormal/FCoreV2PureExprAnf.lean) | Pure scalar comparison / `logNot` C23 `-fwrapv` refinement & ANF sequencing |
| [FermixFormal/FCoreV2ControlExprAndCast.lean](FermixFormal/FCoreV2ControlExprAndCast.lean) | Table 3 integer casts & control-expr (`if`/`match`/`try`/`catch`/`scoped`) ANF→`HirCfg` |
| [FermixFormal/FCoreV2TrappingAndShortCircuit.lean](FermixFormal/FCoreV2TrappingAndShortCircuit.lean) | Trapping scalar ops (`/`, `%`, `<<`, `>>`) UB-freedom & short-circuit `&&`/`||` (`#99`) |
| [FermixFormal/AbiLayoutCore.lean](FermixFormal/AbiLayoutCore.lean) | ISA-agnostic ABI layout, alignment & abstract call-plan core |
| [FermixFormal/AbiClassifier.lean](FermixFormal/AbiClassifier.lean) | SysV AMD64 & Win64/MSVC calling-convention classifier & ABI 1.0 soundness (`fermix#631`) |
| [FermixFormal/X86IsaSubset.lean](FermixFormal/X86IsaSubset.lean) | Minimal x86-64 ISA subset codec round-trip, injectivity & small-step semantics (`#631`) |
| [FermixFormal/NativeX86Lowering.lean](FermixFormal/NativeX86Lowering.lean) | N1/N4 x86-64 stack alignment, callee-saved restore & mixed `(.integer, .sse)` (`#707`) |
| [FermixFormal/SimdPow2TailEquiv.lean](FermixFormal/SimdPow2TailEquiv.lean) | Max pow2 chunk + scalar tail `Simd[T, N]` (`1 ≤ N ≤ 64`) & complete `E6002` boundary |
| [FermixFormal/VlaSimd.lean](FermixFormal/VlaSimd.lean) | VLA SIMD `vsetvl(rem)` active-lane bounds & width-independent equivalence (`fermix#639`) |
| [FermixFormal/Elf64Wx.lean](FermixFormal/Elf64Wx.lean) | ELF64 multi-`PT_LOAD` page alignment, strict W^X & non-overlapping ranges (`fermix#178`) |
| [FermixFormal/WheelInvariants.lean](FermixFormal/WheelInvariants.lean) | X25519 constant-time `cswap` algebra & interval-tree `max_end` invariants |
| [FermixFormal/DagArena.lean](FermixFormal/DagArena.lean) | Append-only DAG arena strict topo-order, acyclicity & hash-consing uniqueness |
| [FermixFormal/Basic.lean](FermixFormal/Basic.lean) | Public export surface re-exporting 33 core `FermixFormal.*` theorems |

## Releases & Governance

- **CalVer releases**: **`vYYYY.MM.DD-<compat>`** (matches `tags: ["v*.*.*"]` in [.github/workflows/release.yml](.github/workflows/release.yml)); first tag **`v2026.12.29-lean4.36`**.
- **Independent kernel CI**: [.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml) runs `nanoda` on daily cron (`0 3 * * *`), `tags: v*`, PR label `run-independent-kernel`, and `workflow_dispatch`.
- **Companion repo**: [fermix-lang/fermix](https://github.com/fermix-lang/fermix) (compiler, runtime, language spec).
- **Rules & registry**: [AGENTS.md](AGENTS.md) · [formalization.yaml](formalization.yaml) · [lean-toolchain](lean-toolchain) · [SECURITY.md](SECURITY.md).
- **Contracts & schemas**: [docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md) · [docs/TRANSLATION_VALIDATION_SCHEMA.md](docs/TRANSLATION_VALIDATION_SCHEMA.md).
- **Roadmap & decisions**: [docs/ROADMAP.md](docs/ROADMAP.md) · [docs/ROADMAP.zh-CN.md](docs/ROADMAP.zh-CN.md) · [docs/DECISIONS.md](docs/DECISIONS.md).
- **Citation**: [CITATION.cff](CITATION.cff) · [.zenodo.json](.zenodo.json).
- **SSOT & contract checks**: [scripts/check_no_secrets.py](scripts/check_no_secrets.py) · [scripts/verify_ssot.py](scripts/verify_ssot.py) · [scripts/verify_ir_contract_sync.py](scripts/verify_ir_contract_sync.py) · [scripts/verify_emitted_lean.py](scripts/verify_emitted_lean.py).

## License & Trademark

Dual-licensed under Apache-2.0 WITH LLVM-exception ([LICENSE](LICENSE)) or MulanPSL-2.0 ([LICENSE-MULAN](LICENSE-MULAN)), at your option.
Use of the Fermix name and logos is governed by the [Fermix Trademark Policy](https://github.com/fermix-lang/.github/blob/main/TRADEMARK.md).
