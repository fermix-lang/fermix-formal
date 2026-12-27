<h3>Architecture Map / 架构总览</h3>

# `fermix-formal` 5-Layer Architecture Map（五层形式化模块架构图）

> This document classifies all **48** `FermixFormal/*.lean` modules without moving or renaming any file (preserving `lakefile.lean`, `scripts/verify_ssot.py`, `TvCli.lean`, `comparator.json`, and downstream SHA pins).
> 本文档在不移动、不重命名任何 `FermixFormal/*.lean` 文件的前提下（保持 `lakefile.lean`、`scripts/verify_ssot.py`、`TvCli.lean`、`comparator.json` 与下游 SHA 锁稳定），将全仓 **48** 个模块划分为五层架构并标注 `#139` 证明深度状态。

## `#139` Proof-Depth Legend（证明深度状态图例）

- **Substantive**：直接对具体操作语义、位向量、字节内存、格理论或编解码器做实质性证明。
- **Upgraded in `VerifiedPipeline.lean`**：原 `Challenge.lean` / 旧模块中的薄模型或断开命题，已在 [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) 中补齐非平凡操作语义定理与负反例见证。
- **Deprecated bridge**：保留原签名以锁定 `SpecCheck.lean`，新代码与审计应以 `VerifiedPipeline.fcore_v2_pipeline_e2e_sound` 为准。
- **Thin-model follow-up**：保留为结构化契约/见证校验层，后续可继续深化至更细粒度机器语义。

---

## Layer 0 — Pure Core & ISA-Agnostic（纯核心与 ISA 无关层，9 modules）

| Module | Role | `#139` Status |
| :--- | :--- | :--- |
| [FermixFormal/Types.lean](../FermixFormal/Types.lean) | Structural `Send` / `Drop` & scalar type granularity (`i8..i64`, `u8..u64`, `f32`, `f64`) | Substantive |
| [FermixFormal/Interval.lean](../FermixFormal/Interval.lean) | Two's-complement `BitVec 64` (`-fwrapv`) interval domain, bitwise masks, `checked_*`/`saturating_*`, unsigned `sub`/`shr` | Substantive |
| [FermixFormal/DagArena.lean](../FermixFormal/DagArena.lean) | Append-only DAG arena strict topological ordering, acyclicity & hash-consing uniqueness | Substantive |
| [FermixFormal/AbiLayoutCore.lean](../FermixFormal/AbiLayoutCore.lean) | Thin ISA-agnostic ABI layout, `alignUp`, `alignedStride`, `LayoutEquiv`, `AbstractCallPlan` | Substantive |
| [FermixFormal/SimdVec.lean](../FermixFormal/SimdVec.lean) | Radix-agnostic `Simd[T, N]` (`Fin n → BitVec w`), pow2 chunk+tail lowering, `splat`/`reduce_add` & `@cpu_has(Avx2)` | Substantive |
| [FermixFormal/SimdPow2TailEquiv.lean](../FermixFormal/SimdPow2TailEquiv.lean) | Maximal pow2 chunk + scalar-tail equivalence (`1 ≤ N ≤ 64`) & complete `E6002` ABI rejection | Substantive |
| [FermixFormal/VlaSimd.lean](../FermixFormal/VlaSimd.lean) | VLA SIMD `vsetvl(rem)` active-lane bounds, zero-tail slice safety & width-independent equivalence (`ADR-16`) | Substantive |
| [FermixFormal/WheelInvariants.lean](../FermixFormal/WheelInvariants.lean) | X25519 constant-time `cswap` algebra & static-pool interval-tree `max_end` pruned query soundness | Substantive |
| [FermixFormal/Generics.lean](../FermixFormal/Generics.lean) | Definition-site generic bound soundness (`ADR-02`) | Substantive |

---

## Layer 1 — Surface Safety & MVS / Capabilities（表层安全与 MVS / 能力层，10 modules）

| Module | Role | `#139` Status |
| :--- | :--- | :--- |
| [FermixFormal/MVS.lean](../FermixFormal/MVS.lean) | Law of Exclusivity (`E1003`), flow-sensitive `sink` + loop fixpoint (`E1002`), LIFO `Drop` | Upgraded in `VerifiedPipeline.lean` (`mvs_exclusive_write_non_interference`, `mvs_overlapping_write_interferes_witness`) |
| [FermixFormal/E2AnfExclusivity.lean](../FermixFormal/E2AnfExclusivity.lean) | Suffix `.inout.`/`.sink.` left-to-right ANF desugaring equivalence & single-move exclusivity | Substantive |
| [FermixFormal/Capabilities.lean](../FermixFormal/Capabilities.lean) | Transitive `using(...)`, multi-cap `raw(S)`, `raw(Mem)` confinement & disjoint thread-heap transfer | Substantive |
| [FermixFormal/CapAttenuation.lean](../FermixFormal/CapAttenuation.lean) | Monotonic capability attenuation lattice `C = Perm × Scope` & PQ/hybrid signing eligibility gate | Substantive |
| [FermixFormal/CapGraph.lean](../FermixFormal/CapGraph.lean) | `Quiver.Monotone` / `Quiver.StrictMono` & capability attenuation DAG theorems | Substantive |
| [FermixFormal/Projection.lean](../FermixFormal/Projection.lean) | `'a`-free 2-level lexical `subscript`/`yield` non-escaping projections (`ADR-03`) | Upgraded in `VerifiedPipeline.lean` (`projection_trace_deref_live`, `projection_drop_while_active_fails_witness`) |
| [FermixFormal/Closures.lean](../FermixFormal/Closures.lean) | Non-escaping lexical closure capture scope & exclusivity checks | Substantive |
| [FermixFormal/BorrowSlice.lean](../FermixFormal/BorrowSlice.lean) | Read-only `in`, non-escaping `Slice`, MVS compatibility & dynamic signed-`i64` subslice triple `N_TRAP(1)` guards | Substantive |
| [FermixFormal/Atomics.lean](../FermixFormal/Atomics.lean) | Release/acquire synchronization, SMP revocation, seq-counter & ticket lock | Thin-model follow-up (full C11/C23 relaxed memory model open) |
| [FermixFormal/PackageDeps.lean](../FermixFormal/PackageDeps.lean) | Package dependency DAG acyclicity, SHA pinning & supply-chain capability confinement | Substantive |

---

## Layer 2 — Single Linear F-Core v2 Spine（单线 F-Core v2 主干层，11 modules）

| Module | Role | `#139` Status |
| :--- | :--- | :--- |
| [FermixFormal/FCoreBCE.lean](../FermixFormal/FCoreBCE.lean) | Bulk-slice overflow-free guards, dominated-guard BCE & zero-byte ghost erasure | Substantive |
| [FermixFormal/CfgDataflow.lean](../FermixFormal/CfgDataflow.lean) | CFG basic-block abstract interpretation (`MoveLat`/`InitLat` semilattices & post-fixpoint soundness) | Substantive |
| [FermixFormal/CoreIrLowering.lean](../FermixFormal/CoreIrLowering.lean) | Surface HIR → Core-IR & flattened binary `CORE_BRANCH` lowering soundness | Substantive |
| [FermixFormal/FCoreV2.lean](../FermixFormal/FCoreV2.lean) | F-Core v2 four-table schema, `LAYOUT_OPAQUE_VWT`, explicit `Expr`/`Load`/`Store` & `E6002` | Substantive |
| [FermixFormal/FCoreV2Lowering.lean](../FermixFormal/FCoreV2Lowering.lean) | F-Core v2 `Expr`/`Load`/`Store` → target lowering, guarded `vector_size` & `@cpu_has(Avx2)` dispatch | Substantive |
| [FermixFormal/FCoreV2PureExprAnf.lean](../FermixFormal/FCoreV2PureExprAnf.lean) | Pure scalar comparison/`logNot` C23 `-fwrapv` refinement & L2R ANF sequencing | Substantive |
| [FermixFormal/FCoreV2ControlExprAndCast.lean](../FermixFormal/FCoreV2ControlExprAndCast.lean) | Explicit integer casts & control-expression (`if`/`match`/`try`/`catch`/`scoped`) ANF→`HirCfg` lowering | Substantive |
| [FermixFormal/FCoreV2TrappingAndShortCircuit.lean](../FermixFormal/FCoreV2TrappingAndShortCircuit.lean) | Guarded trapping div/mod/shift (`i64`/`i32`), `evalExprC23Full` & short-circuit `&&`/`||` ANF lowering | Substantive |
| [FermixFormal/FCoreV2C23Bridge.lean](../FermixFormal/FCoreV2C23Bridge.lean) | Wave H2.3 F-Core v2 → C23 helpers (`evalExprC23`, `v2MemFlagsToC23Ops`, `lowerResilientToC23`) | Deprecated bridge (`fcore_v2_to_c23_e2e_sound` superseded by `VerifiedPipeline`) |
| [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | **Connected E2E `PipelineUnit` soundness (`fcore_v2_pipeline_e2e_sound`)** & `#139` operational upgrades | Substantive (primary E2E entry point) |
| [FermixFormal/DynamicCursorBce.lean](../FermixFormal/DynamicCursorBce.lean) | Dynamic cursor-guard BCE propagation & LE/wildcopy intrinsics | Substantive |

---

## Layer 3 — ABI / Backend / OS Refinement（ABI / 后端 / 内核精化层，11 modules）

| Module | Role | `#139` Status |
| :--- | :--- | :--- |
| [FermixFormal/ResilientABI.lean](../FermixFormal/ResilientABI.lean) | `"FMX1"` VWT layout evolution, ABI v1.0 header/flags, ZST erasure, `T ! E`, thick closures & `.fmxi` | Upgraded in `VerifiedPipeline.lean` (`vwt_evolution_byte_read_safe`, `vwt_evolution_destroy_calls_sym`, `vwt_missing_destructor_fails_closed`) |
| [FermixFormal/PwtMonotonicPrefix.lean](../FermixFormal/PwtMonotonicPrefix.lean) | `"FMX1"` monotonic-prefix PWT 64B header, prefix subtyping & fallback thunk dispatch | Substantive |
| [FermixFormal/ResilientGenericStride.lean](../FermixFormal/ResilientGenericStride.lean) | Resilient generic VWT stride alignment, disjoint element slots & 24B `FmxGenericBufHandle` invariance | Substantive |
| [FermixFormal/C23Refinement.lean](../FermixFormal/C23Refinement.lean) | Restricted C23 Clight-style semantics (`-fwrapv`, alignment-free `memcpy`, stack frames) & witness validator | Substantive |
| [FermixFormal/FlattenAudit.lean](../FermixFormal/FlattenAudit.lean) | Zero-cost `@flatten` escape semilattice & five non-blocking invariants | Thin-model follow-up (validator-level audit) |
| [FermixFormal/AbiClassifier.lean](../FermixFormal/AbiClassifier.lean) | SysV AMD64, Win64/MSVC & AAPCS64 calling-convention classifiers & `LayoutEquiv` homomorphisms | Substantive |
| [FermixFormal/X86IsaSubset.lean](../FermixFormal/X86IsaSubset.lean) | Minimal x86-64 REX/ModRM/SIB/LE codec round-trip, injectivity & `CpuState` small-step semantics | Substantive |
| [FermixFormal/NativeX86Lowering.lean](../FermixFormal/NativeX86Lowering.lean) | N1/N4 SysV 16B stack alignment, callee-saved restoration, live intervals & mixed `(.integer, .sse)` enums | Substantive |
| [FermixFormal/Elf64Wx.lean](../FermixFormal/Elf64Wx.lean) | Native ELF64 multi-`PT_LOAD` page alignment, strict `!(W && X)` W^X & non-overlap | Substantive |
| [FermixFormal/OsKernel.lean](../FermixFormal/OsKernel.lean) | `fermix-os` `vmm`/`spsc`/`pmm` & host-bridge isolation invariants | Substantive |
| [FermixFormal/CapKernelBridge.lean](../FermixFormal/CapKernelBridge.lean) | `fmx-lean-v2` pure-Fermix capability kernel bridge & 4-effect ↔ 8-bit rights mask mapping | Substantive |

---

## Layer 4 — TV / Audit / Comparator（翻译校验 / 审计 / Comparator 层，7 modules）

| Module | Role | `#139` Status |
| :--- | :--- | :--- |
| [FermixFormal/EmitLean.lean](../FermixFormal/EmitLean.lean) | `fmx-lean-v1` proof-obligation export contract (`static requires` `Unknown` → `.lean`) | Upgraded in `VerifiedPipeline.lean` (`emit_lean_interval_cert_sound`, `emit_lean_missing_hyp_counterexample`) |
| [FermixFormal/VerifiedLowering.lean](../FermixFormal/VerifiedLowering.lean) | Verified `defer`/`errdefer`, `@builtin`, `sinkReinit`, loop `break`/`continue`, `try` & `match` lowering | Substantive |
| [FermixFormal/VerifiedDropBceLowering.lean](../FermixFormal/VerifiedDropBceLowering.lean) | Verified `_fmx_drop_<x>` drop flags, field-overwrite drop-before-write & interval-guarded BCE lowering | Substantive |
| [FermixFormal/TranslationValidator.lean](../FermixFormal/TranslationValidator.lean) | Executable `fmx-tv-v1`/`v2` (`drop`, `bce`, `cursor-bce`) witness validator used by `TvCli.lean` | Substantive |
| [FermixFormal/SourceCrossCheck.lean](../FermixFormal/SourceCrossCheck.lean) | Independent `.fmx`/`.c` source cross-checker (`fmx-tv-v3`, kicks `emit_tv.fmx` out of TCB) | Substantive |
| [FermixFormal/BackendTV.lean](../FermixFormal/BackendTV.lean) | Experimental native backend translation validation (RTL lowering, peepholes, spill slots, leaf FP omission) | Substantive |
| [FermixFormal/Basic.lean](../FermixFormal/Basic.lean) | Advertised 33-theorem Comparator export surface matching [Challenge.lean](../Challenge.lean) | Comparator lock (unchanged) |

---

## Verification Flow（验证依赖流）

```mermaid
flowchart LR
    L0["Layer 0: Pure Core (9)"] --> L1["Layer 1: Surface Safety & MVS/Caps (10)"]
    L0 --> L2["Layer 2: F-Core v2 Spine + VerifiedPipeline (11)"]
    L1 --> L2
    L2 --> L3["Layer 3: ABI / Backend / OS (11)"]
    L1 --> L3
    L2 --> L4["Layer 4: TV / Audit / Comparator (7)"]
    L3 --> L4
```
