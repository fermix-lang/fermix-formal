import FermixFormalCore

/-!
# Kernel axiom audit for the zero-axiom core (`AuditAxioms.lean`)

Run with:

```bash
lake env lean AuditAxioms.lean
```

CI wraps this in `scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice`,
rejecting `sorryAx` and any axiom outside the Lean standard triple.
-/

-- FermixFormal.Types
#print axioms FermixFormal.Types.send_no_raw_ptr
#print axioms FermixFormal.Types.enum_raw_ptr_not_send

-- FermixFormal.MVS
#print axioms FermixFormal.MVS.Place.overlaps_symm
#print axioms FermixFormal.MVS.Place.disjoint_diff_first_field
#print axioms FermixFormal.MVS.exclusivity_forbids_rw_and_ww_alias
#print axioms FermixFormal.MVS.stage1_inout_only_misses_rw_alias
#print axioms FermixFormal.MVS.sink_flow_soundness
#print axioms FermixFormal.MVS.single_pass_while_unsound_witness
#print axioms FermixFormal.MVS.lifo_drop_sound

-- FermixFormal.Interval
#print axioms FermixFormal.Interval.bit_and_nonneg_sound
#print axioms FermixFormal.Interval.bit_and_bounds_elim
#print axioms FermixFormal.Interval.bit_and_interval_sound
#print axioms FermixFormal.Interval.bit_or_nonneg_sound
#print axioms FermixFormal.Interval.bit_xor_nonneg_sound
#print axioms FermixFormal.Interval.add_wrap_sound
#print axioms FermixFormal.Interval.sub_wrap_sound
#print axioms FermixFormal.Interval.mul_wrap_sound
#print axioms FermixFormal.Interval.neg_wrap_sound
#print axioms FermixFormal.Interval.checked_add_spec
#print axioms FermixFormal.Interval.checked_sub_spec
#print axioms FermixFormal.Interval.checked_mul_spec
#print axioms FermixFormal.Interval.saturating_add_spec
#print axioms FermixFormal.Interval.saturating_sub_spec
#print axioms FermixFormal.Interval.saturating_mul_spec
#print axioms FermixFormal.Interval.unbounded_add_unsound_under_fwrapv
#print axioms FermixFormal.Interval.eval_cmp_sound

-- FermixFormal.Capabilities
#print axioms FermixFormal.Capabilities.capability_confinement
#print axioms FermixFormal.Capabilities.main_lacks_privileged_caps
#print axioms FermixFormal.Capabilities.send_sink_preserves_disjoint_ownership
#print axioms FermixFormal.Capabilities.disjoint_owned_no_cross_thread_alias
#print axioms FermixFormal.Capabilities.multi_cap_confinement
#print axioms FermixFormal.Capabilities.pure_safe_no_raw_ptr_or_mmio

-- FermixFormal.Projection
#print axioms FermixFormal.Projection.projected_cannot_escape
#print axioms FermixFormal.Projection.yield_mode_consistent
#print axioms FermixFormal.Projection.projection_never_dangles

-- FermixFormal.Generics
#print axioms FermixFormal.Generics.IfaceTy.instParam_subst
#print axioms FermixFormal.Generics.definition_site_generic_soundness

-- FermixFormal.ResilientABI
#print axioms FermixFormal.ResilientABI.vwt_evolution_field_access_safe
#print axioms FermixFormal.ResilientABI.vwt_evolution_destructor_safe
#print axioms FermixFormal.ResilientABI.vwt_reorder_and_add_field_safe

-- FermixFormal.EmitLean
#print axioms FermixFormal.EmitLean.emit_lean_discharge_sound
#print axioms FermixFormal.EmitLean.emit_lean_proven_implies_obligation_holds
#print axioms FermixFormal.EmitLean.emit_lean_unknown_needs_export

-- FermixFormal.CapKernelBridge
#print axioms FermixFormal.CapKernelBridge.cap_attenuate_monotonic
#print axioms FermixFormal.CapKernelBridge.cap_verify_mul_overflow_safe
#print axioms FermixFormal.CapKernelBridge.cap_verify_ok_sound
#print axioms FermixFormal.CapKernelBridge.cap_derive_no_escalation

-- FermixFormal.Atomics
#print axioms FermixFormal.Atomics.release_acquire_syncs_with
#print axioms FermixFormal.Atomics.release_acquire_observes_at_least
#print axioms FermixFormal.Atomics.smp_revocation_forbids_stale_ok
#print axioms FermixFormal.Atomics.relaxed_lacks_release_sync_witness

-- FermixFormal.Closures
#print axioms FermixFormal.Closures.closure_cannot_escape_captured_scope
#print axioms FermixFormal.Closures.closure_captures_respect_exclusivity

-- FermixFormal.OsKernel
#print axioms FermixFormal.OsKernel.vmm_wx_invariant
#print axioms FermixFormal.OsKernel.vmm_rwx_rejected
#print axioms FermixFormal.OsKernel.spsc_mask_in_bounds
#print axioms FermixFormal.OsKernel.spsc_push_preserves_bound
#print axioms FermixFormal.OsKernel.spsc_pop_preserves_bound
#print axioms FermixFormal.OsKernel.pmm_alloc_disjoint

-- FermixFormal.Basic (advertised Comparator surface)
#print axioms FermixFormal.send_no_raw_ptr
#print axioms FermixFormal.enum_raw_ptr_not_send
#print axioms FermixFormal.exclusivity_forbids_rw_and_ww_alias
#print axioms FermixFormal.stage1_inout_only_misses_rw_alias
#print axioms FermixFormal.sink_flow_soundness
#print axioms FermixFormal.single_pass_while_unsound_witness
#print axioms FermixFormal.lifo_drop_sound
#print axioms FermixFormal.bit_and_nonneg_sound
#print axioms FermixFormal.bit_and_interval_sound
#print axioms FermixFormal.add_wrap_sound
#print axioms FermixFormal.unbounded_add_unsound_under_fwrapv
#print axioms FermixFormal.eval_cmp_sound
#print axioms FermixFormal.capability_confinement
#print axioms FermixFormal.send_sink_preserves_disjoint_ownership
#print axioms FermixFormal.projection_never_dangles
#print axioms FermixFormal.sub_wrap_sound
#print axioms FermixFormal.mul_wrap_sound
#print axioms FermixFormal.neg_wrap_sound
#print axioms FermixFormal.checked_add_spec
#print axioms FermixFormal.checked_sub_spec
#print axioms FermixFormal.checked_mul_spec
#print axioms FermixFormal.saturating_add_spec
#print axioms FermixFormal.saturating_sub_spec
#print axioms FermixFormal.saturating_mul_spec
#print axioms FermixFormal.multi_cap_confinement
#print axioms FermixFormal.pure_safe_no_raw_ptr_or_mmio
#print axioms FermixFormal.definition_site_generic_soundness
#print axioms FermixFormal.vwt_evolution_field_access_safe
#print axioms FermixFormal.vwt_evolution_destructor_safe
#print axioms FermixFormal.vwt_reorder_and_add_field_safe
#print axioms FermixFormal.emit_lean_discharge_sound
#print axioms FermixFormal.emit_lean_proven_implies_obligation_holds
#print axioms FermixFormal.emit_lean_unknown_needs_export

#print axioms FermixFormal.PackageDeps.dep_reach_rank_lt
#print axioms FermixFormal.PackageDeps.dep_graph_acyclic
#print axioms FermixFormal.PackageDeps.dep_reach_granted_subset
#print axioms FermixFormal.PackageDeps.supply_chain_cap_confinement
#print axioms FermixFormal.PackageDeps.zero_cap_dep_cannot_exfiltrate
#print axioms FermixFormal.PackageDeps.transitive_deps_sha_pinned
#print axioms FermixFormal.PackageDeps.ambient_dep_poisoning_witness

-- FermixFormal.FCoreBCE
#print axioms FermixFormal.FCoreBCE.bulk_slice_guard_overflow_free
#print axioms FermixFormal.FCoreBCE.naive_bulk_slice_wraparound_witness_u64
#print axioms FermixFormal.FCoreBCE.naive_bulk_slice_wraparound_witness_i64
#print axioms FermixFormal.FCoreBCE.early_exit_false_iff_dominated_guard
#print axioms FermixFormal.FCoreBCE.dominated_guard_bce_index_equiv
#print axioms FermixFormal.FCoreBCE.dominated_guard_bce_loop_equiv
#print axioms FermixFormal.FCoreBCE.early_exit_guard_implies_bce
#print axioms FermixFormal.FCoreBCE.fcore_bce_implies_lean_obligation
#print axioms FermixFormal.FCoreBCE.fcore_module_all_bce_consistent
#print axioms FermixFormal.FCoreBCE.erase_ghost_is_ghost_free
#print axioms FermixFormal.FCoreBCE.erase_ghost_idempotent
#print axioms FermixFormal.FCoreBCE.ghost_erasure_zero_byte_sound
#print axioms FermixFormal.FCoreBCE.erase_ghost_preserves_evalGStmt

-- FermixFormal.VerifiedLowering
#print axioms FermixFormal.VerifiedLowering.core_stmt_is_defer_free
#print axioms FermixFormal.VerifiedLowering.lower_is_defer_free
#print axioms FermixFormal.VerifiedLowering.lowerStmt_simulates
#print axioms FermixFormal.VerifiedLowering.lower_defer_preserves_semantics
#print axioms FermixFormal.VerifiedLowering.lower_preserves_builtin_print
#print axioms FermixFormal.VerifiedLowering.lower_preserves_sink_reinit
#print axioms FermixFormal.VerifiedLowering.lifo_nested_defer_errdefer_retErr
#print axioms FermixFormal.VerifiedLowering.lifo_nested_defer_errdefer_retOk
#print axioms FermixFormal.VerifiedLowering.regression_defer_inline_builtin_print
#print axioms FermixFormal.VerifiedLowering.regression_defer_block_matches_inline_builtin_print
#print axioms FermixFormal.VerifiedLowering.regression_errdefer_only_on_err
#print axioms FermixFormal.VerifiedLowering.buggy_drop_builtin_defer_unsound_witness

-- FermixFormal.TranslationValidator
#print axioms FermixFormal.TranslationValidator.validateWitness_iff
#print axioms FermixFormal.TranslationValidator.validateWitness_sound
#print axioms FermixFormal.TranslationValidator.validateWitness_complete_for_ref
#print axioms FermixFormal.TranslationValidator.validateWitness_mismatch_sound
#print axioms FermixFormal.TranslationValidator.validateWitness_rejects_dropped_defer_builtin
#print axioms FermixFormal.TranslationValidator.validateWitness_rejects_buggy_lower_defer_builtin
#print axioms FermixFormal.TranslationValidator.validateWitness_rejects_swapped_lifo
#print axioms FermixFormal.TranslationValidator.validateWitness_rejects_errdefer_on_retOk
#print axioms FermixFormal.TranslationValidator.validateWitness_rejects_missing_sinkReinit

-- FermixFormal.VerifiedDropBceLowering
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_lowering_preserves_trace
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_unwind_cleared_zero
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_unwind_at_most_once
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_no_double_drop
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_overwrite_drops_old_once
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_cond_move_then_overwrite
#print axioms FermixFormal.VerifiedDropBceLowering.dropFlag_lifo_order
#print axioms FermixFormal.VerifiedDropBceLowering.bce_checked_loop_eq_unchecked_of_le
#print axioms FermixFormal.VerifiedDropBceLowering.bce_unchecked_loop_zero_traps_zero_oob
#print axioms FermixFormal.VerifiedDropBceLowering.bce_guarded_loop_preserves_semantics
#print axioms FermixFormal.VerifiedDropBceLowering.lowerBce_preserves_semantics
#print axioms FermixFormal.VerifiedDropBceLowering.bce_unguarded_lowering_unsound_witness
