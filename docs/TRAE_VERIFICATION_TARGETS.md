<h3>Trae Verification Targets / Trae 校验目标契约表</h3>

# Machine-Checked Verification Targets for `fermix` Stage-1 & `fmx-tv-v3`

> Maps each exact Lean 4 theorem signature in [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) (plus [FermixFormal/AbiLayoutCore.lean](../FermixFormal/AbiLayoutCore.lean), [FermixFormal/ResilientABI.lean](../FermixFormal/ResilientABI.lean), and [FermixFormal/PwtMonotonicPrefix.lean](../FermixFormal/PwtMonotonicPrefix.lean)) to its corresponding `fermix` Stage-1 source file, `fmx-tv-v3` check, and local verification command.
> 将核心 Lean 4 定理签名一一映射至 `fermix` Stage-1 对应源码、`fmx-tv-v3` 校验项与可执行验证命令，供夜间自动化代理直接对齐校验。

| Lean 4 Theorem Signature | Module | `fermix` Stage-1 File | `fmx-tv-v3` Check | Verification Command |
| :--- | :--- | :--- | :--- | :--- |
| `fcore_v2_pipeline_e2e_sound (u : PipelineUnit) (hw : UnitWellWired u) (val : Word)` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/emit_c23.fmx` | `kind: "c23-refinement"` (connected `UnitWellWired`: same `mod`, `fnSig`, `stOp`/`ldOp`, `c23Fn`, `frame`, `-std=c23 -fwrapv`) | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `pipeline_well_wired_concrete_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/emit_c23.fmx` | `kind: "c23-refinement"` non-vacuity anchor | `lake env leanchecker FermixFormal.VerifiedPipeline` |
| `pipeline_missing_wrapv_ub_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/emit_c23.fmx` | `-fwrapv` flag presence gate (`missingWrapvFlag`) | `python scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice` |
| `pipeline_missing_bounds_guard_rejected_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/fcore_v2.fmx` | `v2MemBoundsGuarded` (`checked \|\| elidedExact && proven`) | `lake exe fmx-tv --self-test` |
| `pipeline_unaligned_raw_deref_ub_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/emit_c23.fmx` | `memcpyFixed` `alignedRequired = false` enforcement | `lake exe fmx-tv --self-test` |
| `emit_lean_interval_cert_sound {cert : CheckerCert} (hcert : CheckerCertValid cert) {ρ : VarId → I64}` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `crates/fermix-check/src/interval.rs` | `fmx-lean-v1` `CheckerCert` replay via `Interval.eval_cmp_sound` | `python scripts/verify_emitted_lean.py` |
| `emit_lean_missing_hyp_counterexample` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `crates/fermix-check/src/interval.rs` | Reject obligations missing endpoint interval hypotheses | `lake build -KwarningAsError=true SpecCheck` |
| `vwt_evolution_byte_read_safe {v1 v2 : VWT} {clientFields : List FieldId} (hevo : ABICompatibleEvolution v1 v2 clientFields)` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/abi_vwt.fmx` | `"FMX1"` VWT byte-relocated field read within `v2.size` & disjoint | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `vwt_evolution_destroy_calls_sym {v : VWT} (hv : VWTValid v) (hd : v.hasDestructor = true)` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/abi_vwt.fmx` | `"FMX1"` VWT destructor symbol presence (`execVwtDestroy = .called sym`) | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `vwt_missing_destructor_fails_closed` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/abi_vwt.fmx` | Fail-closed `.missingTrap` when `hasDestructor = true` & `destroySymbol = none` | `lake build -KwarningAsError=true SpecCheck` |
| `mvs_exclusive_write_non_interference {p q : Place} {m : ParamMode} (hex : CallArgsExclusive [⟨.inoutMode, p⟩, ⟨m, q⟩])` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/checker_types.fmx` | `E1003` RW (`inout × let`) & WW (`inout × inout`) disjointness | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `mvs_overlapping_write_interferes_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/checker_types.fmx` | `E1003` regression witness (`writePlace` clobbers overlapping alias) | `lake build -KwarningAsError=true SpecCheck` |
| `projection_trace_deref_live {fs fs' : FullScopeState} {ops : List ScopeOp} (hlive : FullProjectionsLive fs) (htrace : execScopeTrace fs ops = some fs')` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/checker.fmx` | `E1001`/`E1004`/`E1009` non-dangling projection deref across traces | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `projection_drop_while_active_fails_witness` | [FermixFormal/VerifiedPipeline.lean](../FermixFormal/VerifiedPipeline.lean) | `bootstrap/stage1/src/checker.fmx` | Reject dropping owner while active projection exists (`.dangling`) | `lake build -KwarningAsError=true SpecCheck` |
| `stackSlotSize_mod8` / `layoutEquiv_trans` | [FermixFormal/AbiLayoutCore.lean](../FermixFormal/AbiLayoutCore.lean) | `bootstrap/stage1/src/abi_layout.fmx` | ISA-agnostic `LayoutEquiv` & 8-byte stack-slot alignment | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `vwt_phase0_hardened_iff` / `abi_header_zero_padding_layout` | [FermixFormal/ResilientABI.lean](../FermixFormal/ResilientABI.lean) | `bootstrap/stage1/src/abi_vwt.fmx` | `FmxAbiHeader` 16B zero-padding & `reserved[2]` zero-init contract | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |
| `pwt_dispatch_sound` / `prefixSub_append_valid` | [FermixFormal/PwtMonotonicPrefix.lean](../FermixFormal/PwtMonotonicPrefix.lean) | `bootstrap/stage1/src/abi_pwt.fmx` | `"FMX1"` monotonic-prefix PWT bounds & fallback thunk dispatch | `lake build -KwarningAsError=true FermixFormalCore SpecCheck` |

## Standard Gate Command Sequence（标准一键门禁）

```bash
lake build -KwarningAsError=true FermixFormalCore SpecCheck
lake build
python scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice
python tools/audit_inventory.py --check-docs
python scripts/verify_ssot.py
python -m unittest discover -s tests -p "test_*.py" -v
```
