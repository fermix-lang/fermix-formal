<h3>English | <a href="README.zh-CN.md">简体中文</a></h3>

# Fermix Formal — Lean 4 Memory Safety Metatheory

[![Secret and layout gate](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml)
[![Lean 4 CI](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml)
[![Independent kernel (nanoda)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml)
[![License: Apache-2.0 WITH LLVM-exception OR MulanPSL-2.0](https://img.shields.io/badge/License-Apache--2.0%20WITH%20LLVM--exception%20OR%20MulanPSL--2.0-blue.svg)](LICENSE-MULAN)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25446058.svg)](https://doi.org/10.5281/zenodo.25446058)

Machine-checked **Lean v4.36.0** (zero external dependencies) formalization of the memory-safety,
concurrency-safety, and static-contract soundness properties of the
[Fermix](https://github.com/fermix-lang/fermix) systems programming language (`fermix v1.0.0-beta.1`,
`ABI 1.0.0-beta.2` (`FMX1`), `SPEC.md`, ADR-01 through ADR-13).

> **Design goal:** Prove *exactly* what guarantees make Fermix strictly memory-safe and
> data-race-free without `'a` lifetimes, **and** expose every concrete gap where the current
> Stage-0/Stage-1 compiler falls short — turning formal proofs directly into an executable
> compiler hardening roadmap ([docs/ROADMAP.md](docs/ROADMAP.md) ·
> [中文路线图](docs/ROADMAP.zh-CN.md)).

---

## Architecture: Statement / Proof Separation & Triple Verification

This repository follows the strict **Comparator (Challenge–Solution)** formalization standard:

| Component | Role | Rules |
| :--- | :--- | :--- |
| [Challenge.lean](Challenge.lean) | Standalone statement surface (definitions + advertised theorems) | **Only** file allowed to contain `sorry` |
| [Solution.lean](Solution.lean) | Comparator proof entry point (`import FermixFormal.Basic`) | Zero `sorry`, zero custom axioms |
| [FermixFormalCore.lean](FermixFormalCore.lean) | Zero-axiom core aggregator | Must transitively import every `FermixFormal/*.lean` |
| [SpecCheck.lean](SpecCheck.lean) | Read-only definition (`rfl`), statement (`exact`), and anchor (`decide`) locks | Compiled with `-KwarningAsError=true` |
| [AuditAxioms.lean](AuditAxioms.lean) | `#print axioms` audit for every core theorem | Strictly within `{propext, Quot.sound, Classical.choice}` |
| [comparator.json](comparator.json) | Comparator manifest (`enable_nanoda: true`) | Mechanically cross-checked by [scripts/verify_ssot.py](scripts/verify_ssot.py) |
| [formalization.yaml](formalization.yaml) | Structured formalization registry metadata | Bidirectional SSOT with [lean-toolchain](lean-toolchain) and CI |

Verification layers in CI:
1. **Lean 4 kernel**: `lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck`
2. **Standalone `leanchecker`**: per-module `.olean` kernel replay
3. **Independent Rust kernel (`nanoda`)**: `lean4export` + `nanoda_bin` from-scratch type checking in [.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml)
4. **SSOT & Secret gates**: [scripts/check_no_secrets.py](scripts/check_no_secrets.py), [scripts/verify_ssot.py](scripts/verify_ssot.py), [scripts/check_axioms.py](scripts/check_axioms.py)

---

## Verified Core Modules (39 modules, 889 theorems — 810 public / 79 private helpers — / 745 defs, 780 `#print axioms` audit entries, `Lean v4.36.0`, zero `sorry`, zero custom axioms)

| Module | Pillar | Key Proved Theorems & Compiler Gap Witnesses |
| :--- | :--- | :--- |
| [FermixFormal/Types.lean](FermixFormal/Types.lean) | Structural `Send` & `Drop` (ADR-01, ADR-12) | `send_no_raw_ptr`; **Gap #4 witness** `enum_raw_ptr_not_send` (historically missed `enum` raw-pointer payloads in Stage-1; **closed** in `fermix` PR #42 / `d72a325`) |
| [FermixFormal/MVS.lean](FermixFormal/MVS.lean) | MVS Exclusivity, Flow-Sensitive `sink` & LIFO `Drop` (SPEC §3.1–3.2) | `exclusivity_forbids_rw_and_ww_alias`, `sink_flow_soundness`, `lifo_drop_sound`; **Gap #1 witness** `stage1_inout_only_misses_rw_alias` (`f(inout x, x)`) & **Gap #2 witness** `single_pass_while_unsound_witness` (`while { sink x; }`) (**both closed** in `fermix` PR #42 / `d72a325`) |
| [FermixFormal/Interval.lean](FermixFormal/Interval.lean) | `BitVec 64` (`-fwrapv`) Intervals, Checked/Saturating Ops & Dual-Track `where` (ADR-04, ADR-12, ADR-13, F1) | `bit_and_nonneg_sound`, `bit_and_bounds_elim`, `bit_and_interval_sound`, `bit_or_nonneg_sound`, `bit_xor_nonneg_sound`, `add_wrap_sound`, `sub_wrap_sound`, `mul_wrap_sound`, `neg_wrap_sound`, `checked_*_spec`, `saturating_*_spec`, `eval_cmp_sound`, `unsigned_sub_const_sound`, `unsigned_sub_const_shifted_of_ge`, `unsigned_sub_const_top_of_lt`, `unsigned_sub_underflow_bug8_witness`; **Gap #5 / Roadmap G3 witness** `unbounded_add_unsound_under_fwrapv` (`I64_MAX + 1 < 0`; Stage-0 `interval.rs` **closed** in `fermix` PR #37 / `4934c72`, Stage-1 interval port **open**) |
| [FermixFormal/Capabilities.lean](FermixFormal/Capabilities.lean) | Transitive `using(...)`, Multi-Cap `raw(S)`, Raw Pointer/MMIO Confinement & Zero-Data-Race Concurrency (ADR-09, ADR-12, F2) | `capability_confinement`, `main_lacks_privileged_caps`, `multi_cap_confinement`, `pure_safe_no_raw_ptr_or_mmio`, `send_sink_preserves_disjoint_ownership`, `disjoint_owned_no_cross_thread_alias` |
| [FermixFormal/CapAttenuation.lean](FermixFormal/CapAttenuation.lean) | Monotonic Capability Attenuation Lattice (`C = Perm × Scope`) & Core PQ/Hybrid Signing Gate (`fermix#209`, ABI `1.0.0-beta.2` `FMX1`) | `attenuate_le_parent`, `attenuateChain_le_parent`, `attenuateChain_untrusted_asm_collapse`, `attenuateChain_untrusted_asm_strips_all_privileged`, `scope_inter_cross_guest`, `attenuate_cross_guest_request_none`, `attenuate_cross_guest_ceiling_none`, `ceiling_fail_closed_bot`, `attenuate_invalid_sig_eq_bot`, `attenuate_rejected_or_unsigned_eq_bot`, `ceiling_perm_reserved_clear`, `attenuate_perm_reserved_clear`, `classifySigAlg_0103`, `classifySigAlg_unassigned_fail_closed`, `classifyHashAlg_reserved_fail_closed`, `algHashCompatible_0005_01`, `algHashCompatible_0004_02`, `ceiling_incompatible_alg_hash_bot`, `attenuate_incompatible_alg_hash_eq_bot`, `algHash_0005_01_fail_closed_witness`, `algHash_0004_02_fail_closed_witness`, `attenuate_ring0_bridge_isolated`, `attenuate_legacy_classical_no_ring0_bridge`, `attenuate_extension_non_core_no_ring0_bridge`, `attenuate_rejected_or_unsigned_no_ring0_bridge`, `coreHybrid_kernel_eligible_witness`, `extensionNonCore_rejected_for_ring0_witness`, `multihop_raw_asm_taint_witness`, `cross_guest_isolation_witness` |
| [FermixFormal/Projection.lean](FermixFormal/Projection.lean) | Non-Escaping `subscript`/`yield` Regions (ADR-03) | `projected_cannot_escape`, `yield_mode_consistent`, `projection_never_dangles` |
| [FermixFormal/Generics.lean](FermixFormal/Generics.lean) | Definition-Site Generic Bound Soundness (ADR-02, F3) | `definition_site_generic_soundness` |
| [FermixFormal/ResilientABI.lean](FermixFormal/ResilientABI.lean) | `"FMX1"` `resilient struct` Value Witness Table Layout Evolution (`ABI 1.0.0-beta.2`, ADR-01, F3) | `vwt_evolution_field_access_safe`, `vwt_evolution_destructor_safe`, `vwt_reorder_and_add_field_safe`, `vwt_phase0_zero_padding_layout`, `vwt_phase0_hardened_iff` (`fermix#138` Phase 0 `abi_minor` + `proof_alg` + zero-init `reserved[2]`) |
| [FermixFormal/PwtMonotonicPrefix.lean](FermixFormal/PwtMonotonicPrefix.lean) | `"FMX1"` Monotonic-Prefix Protocol Witness Table (PWT) Layout, Subtyping & Fallback Dispatch (`fermix#138` Phase 1 P4) | `pwt_header_zero_padding_layout`, `pwt_slot_in_bounds_iff`, `prefixSub_refl`, `prefixSub_trans`, `prefixSub_preserves_slot`, `prefixSub_append_valid`, `pwt_dispatch_sound`, `pwt_hot_upgrade_v1_0_to_v1_1_witness` |
| [FermixFormal/ResilientGenericStride.lean](FermixFormal/ResilientGenericStride.lean) | Explicit `@export` Resilient Generics VWT Stride, Slot Disjointness, Capacity Bounds & 3-Word Handle Invariance (`fermix#138` Phase 2 G3) | `alignedStride_spec`, `elem_slots_disjoint`, `elem_slots_no_shared_byte`, `capacity_bounded_index_safe`, `generic_buf_handle_lp64_zero_padding`, `generic_buf_handle_layout_invariant`, `resilient_t_v1_0_to_v1_1_witness`, `naive_raw_size_stride_misaligned_witness` |
| [FermixFormal/EmitLean.lean](FermixFormal/EmitLean.lean) | `fermix1 emit-lean` Proof-Obligation Export Contract (`fmx-lean-v1`, F4) | `emit_lean_discharge_sound`, `emit_lean_proven_implies_obligation_holds`, `emit_lean_unknown_needs_export` ([docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md), [scripts/verify_emitted_lean.py](scripts/verify_emitted_lean.py)) |
| [FermixFormal/CapKernelBridge.lean](FermixFormal/CapKernelBridge.lean) | `fmx-lean-v2` implementation bridge (`bridge/cap_kernel.fmx`, `fermix-os#11` pure capability kernel) | `cap_attenuate_monotonic`, `cap_verify_mul_overflow_safe`, `cap_verify_ok_sound`, `cap_derive_no_escalation` (1:1 synced via [bridge/fmx_to_lean.py](bridge/fmx_to_lean.py), 20,000-vector Lean 4 ↔ C99 differential oracle in [bridge/verify_bridge.py](bridge/verify_bridge.py), contract in [docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md)) |
| [FermixFormal/Atomics.lean](FermixFormal/Atomics.lean) | Weak memory orderings (`fermix#32`) & SMP revocation | `release_acquire_syncs_with`, `release_acquire_observes_at_least`, `smp_revocation_forbids_stale_ok`, counterexample `relaxed_lacks_release_sync_witness` |
| [FermixFormal/Closures.lean](FermixFormal/Closures.lean) | Non-escaping lexical closures (`fermix#35` E2) | `closure_cannot_escape_captured_scope`, `closure_captures_respect_exclusivity` |
| [FermixFormal/OsKernel.lean](FermixFormal/OsKernel.lean) | `fermix-os` kernel subsystems (`vmm.fmx`, `spsc.fmx`, `pmm.fmx`) | `vmm_wx_invariant`, `vmm_rwx_rejected`, `vmm_user_rwx_rejected`, `vmm_all_nine_modes_exact`, `vmm_kernel_modes_no_user`, `vmm_user_modes_set_user`, `vmm_mmio_sets_pcd_pwt_nx`, `host_bridge_ambient_root_rejected`, `host_bridge_cross_guest_channel_denied`, `host_bridge_authorized_owner`, `host_bridge_authorizes_scope_subset`, `spsc_mask_in_bounds`, `spsc_push_preserves_bound`, `spsc_pop_preserves_bound`, `pmm_alloc_disjoint` |
| [FermixFormal/PackageDeps.lean](FermixFormal/PackageDeps.lean) | Package dependency DAG acyclicity, 40/64-char SHA lockfile pinning, and supply-chain capability confinement | `dep_graph_acyclic`, `supply_chain_cap_confinement`, `zero_cap_dep_cannot_exfiltrate`, `transitive_deps_sha_pinned`, `ambient_dep_poisoning_witness` |
| [FermixFormal/FCoreBCE.lean](FermixFormal/FCoreBCE.lean) | Stage-1 F-Core bulk-slice bounds, dominated-guard BCE, unified F-Core IR consistency & zero-byte ghost erasure (`fermix#85`, `fermix#93`) | `bulk_slice_guard_overflow_free`, `naive_bulk_slice_wraparound_witness_u64`, `naive_bulk_slice_wraparound_witness_i64`, `dominated_guard_bce_loop_equiv`, `early_exit_guard_implies_bce`, `fcore_bce_implies_lean_obligation`, `ghost_erasure_zero_byte_sound` |
| [FermixFormal/VerifiedLowering.lean](FermixFormal/VerifiedLowering.lean) | Phase 1 Verified Lowering & Translation Validation (`defer` / `errdefer`, `@builtin`, `sinkReinit`, loop `break`/`continue` `defer`, `fermix#112`) | `lower_is_defer_free`, `lower_defer_preserves_semantics`, `lower_preserves_builtin_print`, `lower_preserves_sink_reinit`, `lifo_nested_defer_errdefer_retErr`, `lifo_nested_defer_errdefer_retOk`, `lowerLoopIter_preserves_semantics`, `lowerLoop_preserves_trace`, `loop_defer_lifo_on_continue_and_break`, counterexamples `buggy_drop_builtin_defer_unsound_witness` & `buggy_skip_loop_defer_on_continue_break_unsound_witness` |
| [FermixFormal/TranslationValidator.lean](FermixFormal/TranslationValidator.lean) | Phase 2 & 3b Executable Translation Validator (`fmx-tv`, `fmx-tv-v1` + `fmx-tv-v2` `drop`/`bce`/`cursor-bce`, `fermix#106`, `fermix#102`) | `validateWitness_*` (`fmx-tv-v1`), `validateDropWitness_*` (`drop`), `validateBceWitness_*` (`bce`), `validateCursorBceWitness_sound`, `validateCursorBceWitness_complete`, `validateCursorBceWitness_rejects_elided_oob_load_u64_le`, `validateCursorBceWitness_rejects_violated_guard` (CLI `lake exe fmx-tv` in [TvCli.lean](TvCli.lean), schema [docs/TRANSLATION_VALIDATION_SCHEMA.md](docs/TRANSLATION_VALIDATION_SCHEMA.md)) |
| [FermixFormal/VerifiedDropBceLowering.lean](FermixFormal/VerifiedDropBceLowering.lean) | Phase 3a Verified Automatic `Drop`-Flag (`_fmx_drop_<x>`), Struct Field-Overwrite Drop-Before-Write & Interval-Guarded BCE Lowering (`fermix#106`, `fermix#112`) | `dropFlag_lowering_preserves_trace`, `dropFlag_unwind_cleared_zero`, `dropFlag_unwind_at_most_once`, `dropFlag_no_double_drop`, `dropFlag_overwrite_drops_old_once`, `dropFlag_cond_move_then_overwrite`, `dropFlag_lifo_order`, `bce_checked_loop_eq_unchecked_of_le`, `bce_unchecked_loop_zero_traps_zero_oob`, `bce_guarded_loop_preserves_semantics`, `lowerBce_preserves_semantics`, `fieldDrop_lowering_preserves_trace`, `struct_field_overwrite_drop_before_write_sound`, counterexamples `bce_unguarded_lowering_unsound_witness` & `buggy_direct_field_overwrite_leaks_old_value_witness` |
| [FermixFormal/DynamicCursorBce.lean](FermixFormal/DynamicCursorBce.lean) | Dynamic Cursor-Guard BCE Propagation & Fixed-Width LE/Wildcopy Intrinsics (`@load_u16_le`, `@load_u32_le`, `@load_u64_le`, `@copy_8`, `@copy_16`, `fermix#102`) | `cursor_guard_offset_in_bounds`, `cursor_guard_bce_read_equiv`, `cursor_guard_advance_preserves`, `load_u16_le_sound`, `load_u32_le_sound`, `load_u64_le_sound`, `copy_8_sound`, `copy_16_sound`, `lz4_hot_loop_discharges_all_intrinsics`, plus 4 OOB counterexample witnesses (`cursor_guard_violated_oob_witness`, `cursor_offset_exceeds_margin_oob_witness`, `load_le_violated_guard_oob_witness`, `wildcopy_violated_guard_oob_witness`) |
| [FermixFormal/CfgDataflow.lean](FermixFormal/CfgDataflow.lean) | Wave 5 CFG Basic-Block Abstract Interpretation Soundness (`fmx-tv-v3` `kind: "cfg"`, `fermix#113` F3) | Join-semilattice laws for `MoveLat` (2-bit OR) & `InitLat` (`UninitBuf`), `stepOpAbs_sound`, `stepOpsAbs_sound`, `cfg_block_sound`, `cfg_postfixpoint_sound`, `cfg_dead_edge_pruned`, `validateCfgWitness_sound`, plus `E1002` / `E3001` / unsound-edge counterexamples |
| [FermixFormal/CoreIrLowering.lean](FermixFormal/CoreIrLowering.lean) | Wave 5 & Wave 9 Whole-Function Surface HIR → Core-IR & Flattened Binary `CORE_BRANCH` Lowering Soundness (`fmx-tv-v3` `kind: "core-ir"`, `fermix#113` F1, `fermix#124` A3) | `match_enum_lowering_no_stuck`, `try_catch_errdefer_lifo_sound`, `closure_env_capture_sound`, `monomorph_topo_acyclic`, `monomorph_instance_unique`, `validateCoreIrWitness_sound`, `erase_branch_kind_tags_preserves_semantics`, `flatten_surf_branch_preserves_semantics` (`if`/`match`/`catch =>` → uniform `CORE_BRANCH` + `CORE_BIND`), plus 5 bug-catching counterexamples |
| [FermixFormal/C23Refinement.lean](FermixFormal/C23Refinement.lean) | Wave 6 Core-IR → Restricted C23 Operational Semantics, Semantic Refinement & UB-Freedom (`fmx-tv-v3` `kind: "c23-refinement"`, `fermix#113` F2) | `wrapv_add_refines_core_bv64`, `wrapv_sub_refines_core_bv64`, `wrapv_mul_refines_core_bv64`, `memcpy_fixed_alignment_free_ub_free`, `stack_frame_lifetime_ub_free`, `validateC23Function_sound`, `validateC23Witness_sound`, plus 5 UB counterexamples |
| [FermixFormal/FlattenAudit.lean](FermixFormal/FlattenAudit.lean) | Wave 7 Zero-Cost Abstraction Formal Audit (`fmx-tv-v3` `kind: "flatten-audit"`, `fermix#120` Z1) | `EscapeState` join-semilattice laws, `no_escape_sroa_eligible`, `disjoint_aliasing_vectorizable`, `direct_calls_inlinable`, `no_top_interval_scev_bounded`, `pure_no_assert_reorderable`, `validateFlattenFn_sound`, `validateFlattenWitness_sound`, `unsigned_sub_guarded_preserves_flatten_bce`, `unsigned_sub_unguarded_forces_top_forbids_bce`, `validateFlattenFn_rejects_unguarded_unsigned_sub`, plus 7 blocker counterexamples |
| [FermixFormal/BorrowSlice.lean](FermixFormal/BorrowSlice.lean) | Wave 8 & Wave 9 Explicit Read-Only Borrow `in`, Non-Escaping `Slice` MVS Semantics & `fmx-tv-v3` Witness Validator (`kind: "borrow-slice"`, `fermix#124` A1/A2) | `in_borrow_shared_read_sound`, `in_borrow_zero_copy_no_escape`, `inout_in_alias_rejected`, `in_borrow_mutation_rejected`, `mut_slice_overlap_rejected`, `slice_escape_rejected`, `slice_inbounds_safe`, `validateBorrowSliceWitness_sound`, plus 5 validator counterexamples |
| [FermixFormal/SourceCrossCheck.lean](FermixFormal/SourceCrossCheck.lean) | Wave 11 Independent `.fmx`/`.c` Source Cross-Checker & Dynamic Lower-Bound Sub-Slice Soundness (kicks `emit_tv.fmx` out of TCB) | `source_cross_check_sound`, `c_body_trap_free_sound`, `flatten_set_bijection_sound`, `subslice_bounds_no_underflow`, `subslice_offset_in_bounds`, `subslice_empty_one_past_end_safe`, `subslice_preserves_flatten_safety`, `source_cross_check_unsigned_sub_sound` (`fermix-formal#26` dominating lower-bound audit for `arr[x - k]`), plus 10 kernel-certified positive/adversarial witnesses |
| [FermixFormal/BackendTV.lean](FermixFormal/BackendTV.lean) | Experimental Native Backend Translation Validation (`BitVec 64`, spill-slot semantics, RTL lowering, peepholes & leaf frame-pointer omission, `fermix#121`, ADR-F04) | `lower_rtl_to_mach_sound`, `regalloc_injective_sound`, `leaf_omit_fp_sound`, `mach_spill_reload_elim_sound`, `lea_rr_fusion_sound`, `lea_ri_fusion_sound`, `rtl_const_fold_*`, `rtl_alg_*`, `rtl_dce_pure_def`, `rtl_strength_reduce_shl` |
| [FermixFormal/FCoreV2.lean](FermixFormal/FCoreV2.lean) | F-Core v2 Canonical Four-Table Schema, `LAYOUT_OPAQUE_VWT` Invariance, Explicit `Expr`/`Load`/`Store` Semantics & `E6002` SIMD ABI Boundary (`fermix#167`) | `opaque_vwt_hides_internal_offsets`, `resilient_layout_evolution_preserves_handle`, `frozen_layout_fields_disjoint_and_aligned`, `fcore_v2_expr_eval_deterministic`, `fcore_v2_load_store_sound`, `simd_byval_abi_rejected_e6002` |
| [FermixFormal/E2AnfExclusivity.lean](FermixFormal/E2AnfExclusivity.lean) | E2 Suffix `.inout.` / `.sink.` Left-to-Right ANF Binding Desugaring Equivalence, Exclusive Borrow & Single-Move Exclusivity (`fermix#177`) | `suffix_resolve_eq_prefix`, `suffix_anf_equiv_prefix_anf`, `anfDesugar_bindings_left_to_right`, `suffix_exclusive_iff_prefix`, `suffix_inout_no_alias_conflict`, `suffix_sink_move_sequence_eq_prefix`, `suffix_sink_no_double_free`, `suffix_sink_repeated_move_rejected`, `suffix_inout_alias_rejected_witness` |
| [FermixFormal/SimdVec.lean](FermixFormal/SimdVec.lean) | Radix-Agnostic `Simd[T, N]` (`Fin n → BitVec w`), Power-of-Two Chunk + Scalar-Tail Lowering, Scalar Broadcast (`splat`) & Integer `reduce_add` Equivalence, and `@cpu_has(Avx2)` Capability Discharge (`fermix#167`, `fermix#98a`) | `pow2_chunk_plus_tail_partition`, `chunk_tail_map_equiv`, `chunk_tail_core_ops_equiv`, `chunk_tail_splat_mul_equiv`, `chunkTailReduceAdd_lower`, `non_pow2_vec3_k4_witness`, `non_pow2_vec5_k4_witness`, `non_pow2_vec9_k8_witness`, `non_pow2_vec27_k8_witness`, `cpu_has_cap_discharge_sound`, `if_cpu_has_avx2_discharges_then_branch` |
| [FermixFormal/FCoreV2Lowering.lean](FermixFormal/FCoreV2Lowering.lean) | F-Core v2 Explicit `Expr`/`Load`/`Store` → C23/N1 Lowering, Guarded `vector_size` (`__SSE2__`/`__AVX__`) vs Scalar Fallback & `@cpu_has(Avx2)` Branch Soundness (`fermix#167` Phase 2.2) | `lowerExpr_sound`, `lowerV2Stmt_sound`, `lower_store_load_roundtrip`, `lower_non_aliasing_store_load_preserves`, `simd_multistep_chunk_tail_equiv`, `selectVectorTier_legal`, `guarded_vector_size_equiv_scalar`, `guarded_vector_size_target_independent`, `cap_confined_implies_no_trap`, `cpu_has_branch_confinement_and_equiv`, `cpu_has_simd_dispatch_equiv`, counterexamples `unguarded_vector_size_mismatch_witness` & `unguarded_avx2_call_violates_confinement_witness` |
| [FermixFormal/FCoreV2C23Bridge.lean](FermixFormal/FCoreV2C23Bridge.lean) | End-to-End F-Core v2 → Restricted C23 `-fwrapv` Refinement, `LAYOUT_OPAQUE_VWT` ABI Bridge & `Simd[T, N]` UB-Freedom (`fermix#167` Phase 2.3) | `fcore_v2_expr_wrapv_refines_c23`, `expr_v2_lowering_c23_wrapv_bridge`, `v2_load_store_c23_ub_free`, `resilient_v2_c23_abi_safe`, `simd_v2_c23_refines_ub_free`, `fcore_v2_to_c23_e2e_sound`, counterexamples `unguarded_signed_overflow_without_wrapv_ub_witness`, `exposing_resilient_offsets_breaks_abi_witness` & `unaligned_raw_deref_c23_ub_witness` |
| [FermixFormal/FCoreV2PureExprAnf.lean](FermixFormal/FCoreV2PureExprAnf.lean) | Pure Scalar Comparison & `logNot` Fragment (`fc2_expr_is_pure_scalar`) C23 `-fwrapv` Refinement & Explicit ANF-Sequencing Soundness | `fcore_v2_pure_expr_eval_deterministic`, `evalPureExpr_embedExpr`, `pure_scalar_classifier_excludes_effectful_ops`, `pure_expr_wrapv_refines_c23`, `pure_cmp_produces_canonical_bool`, `pure_cmp_lognot_c23_ub_free_witness`, `anf_lowering_preserves_l2r_and_mem`, counterexample `unordered_c_binop_violates_determinism_witness` |
| [FermixFormal/NativeX86Lowering.lean](FermixFormal/NativeX86Lowering.lean) | N1/N4 Native x86_64 Backend Invariants: SysV 16-Byte Stack Alignment, Callee-Saved Restoration, Live-Interval Allocation & F-Core v2 Lowering | `frameBytes_mod16`, `prologue_preserves_16b_alignment`, `prologue_epilogue_rsp_roundtrip`, `callee_saved_restore`, `caller_saved_preserved`, `live_interval_allocation_disjoint_at`, `compileExpr_preserves`, `compileCond_branch_equiv` |
| [FermixFormal/SimdPow2TailEquiv.lean](FermixFormal/SimdPow2TailEquiv.lean) | Maximal Power-of-Two Chunk + Scalar-Tail `Simd[T, N]` Equivalence (`1 ≤ N ≤ 64`), Scalar Broadcast / Integer `reduce_add` Equivalence & Complete `E6002` ABI Boundary Rejection | `maxPow2BlockWidth_legal`, `maxPow2BlockWidth_pos_and_le`, `maxPow2BlockWidth_greatest`, `max_pow2_chunk_tail_unary_equiv`, `max_pow2_chunk_tail_binary_equiv`, `max_pow2_chunk_tail_core_ops_equiv`, `max_pow2_chunk_tail_splat_mul_equiv`, `max_pow2_chunk_tail_reduce_add_equiv`, `max_pow2_broadcast_reduce_pipeline_equiv`, `non_pow2_max_chunk_count_witness`, `max_pow2_vec7_witness`, `max_pow2_vec31_witness`, `max_pow2_reduce_add_vec7_witness`, `max_pow2_reduce_add_vec31_witness`, `e6002_fn_abi_iff_violation`, `e6002_resilient_field_iff_violation`, `e6002_ok_implies_no_violation`, `e6002_complete_boundary_witness` |
| [FermixFormal/Elf64Wx.lean](FermixFormal/Elf64Wx.lean) | Native ELF64 Multi-`PT_LOAD` (`R-X` / `R--` / `RW-`) Page Alignment, Strict `!(W && X)` W^X & Non-Overlapping Virtual Address Range Invariants (`fermix#178`) | `mkRx_wx_safe`, `mkRo_wx_safe`, `mkRw_wx_safe`, `mkRwx_violates_wx`, `isCanonicalPerm_wx_safe`, `checkWxAll_sound`, `checkPageAligned_sound`, `checkNonOverlapping_sound`, `NonOverlapping.disjoint_getElem`, `elf64_wx_invariant`, `elf64_segments_disjoint`, `elf64_segments_page_aligned`, `exampleSegments_wx_and_disjoint`, `rwx_segment_rejected`, `overlapping_segments_rejected` |
| [FermixFormal/WheelInvariants.lean](FermixFormal/WheelInvariants.lean) | X25519 Constant-Time Branch-Free `cswap` Algebra & Static Node-Pool Interval-Tree `max_end` Invariants | `bitMask_false`, `bitMask_true`, `cswap_zero_identity`, `cswap_one_swap`, `cswap_involution`, `subtree_max_end_upper_bound`, `reachable_interval_hi_le_maxEnd`, `pruned_subtree_no_overlap`, `query_sound`, `query_complete`, `query_sound_and_complete`, `interval_pool_concrete_witness` |
| [FermixFormal/DagArena.lean](FermixFormal/DagArena.lean) | Append-Only DAG Arena Strict Topological Ordering, Acyclicity & Hash-Consing Canonical Handle Uniqueness | `reaches_lt_of_topoOrdered`, `acyclic_of_topoOrdered`, `no_self_loop_of_topoOrdered`, `no_two_cycle_of_topoOrdered`, `reaches_asymm_of_topoOrdered`, `find?_sound`, `find?_complete`, `intern_hit_unchanged`, `intern_preserves_get?`, `intern_idempotent`, `intern_canonical_unique`, `intern_preserves_wellFormed`, `intern_preserves_acyclic`, `dagArena_concrete_witness` |
| [FermixFormal/Basic.lean](FermixFormal/Basic.lean) | Advertised Comparator Surface | Re-exports all 33 advertised `FermixFormal.*` theorems matching [Challenge.lean](Challenge.lean) |

---

## Local Verification

Requires Lean `v4.36.0` (automatically selected via `elan` from [lean-toolchain](lean-toolchain))
and Python 3:

```bash
# Install pre-commit secret/layout guard once per clone
git config core.hooksPath .githooks

# Lightweight governance & SSOT gates
python3 scripts/check_no_secrets.py --tree
python3 scripts/verify_ssot.py

# Full Lean 4 build with warnings-as-errors + axiom audit + leanchecker
lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck
lake build Challenge
python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice
lake env leanchecker FermixFormalCore
lake exe fmx-tv --self-test
```

---

## Documentation & Governance

- **Memory Safety Audit & Compiler Hardening Roadmap**: [docs/ROADMAP.md](docs/ROADMAP.md) · [docs/ROADMAP.zh-CN.md](docs/ROADMAP.zh-CN.md)
- **`fermix1 emit-lean` & Bridge Contract (`fmx-lean-v1` / `fmx-lean-v2`)**: [docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md)
- **Translation Validation Witness Schema (`fmx-tv-v1`, `fmx-tv-v2` & `fmx-tv-v3`)**: [docs/TRANSLATION_VALIDATION_SCHEMA.md](docs/TRANSLATION_VALIDATION_SCHEMA.md)
- **Architecture Decisions**: [docs/DECISIONS.md](docs/DECISIONS.md)
- **Agent & Contributor Discipline**: [AGENTS.md](AGENTS.md) · [SECURITY.md](SECURITY.md)
- **Citation**: [CITATION.cff](CITATION.cff) · [.zenodo.json](.zenodo.json)

## License

Dual-licensed under Apache License 2.0 with LLVM Exceptions ([LICENSE](LICENSE)) or Mulan Permissive Software License
v2 ([LICENSE-MULAN](LICENSE-MULAN)), at your option.

## Trademark

Use of the Fermix name and logos is governed by the [Fermix Trademark Policy](https://github.com/fermix-lang/.github/blob/main/TRADEMARK.md).
