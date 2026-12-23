<h3><a href="README.md">English</a> | 简体中文</h3>

# Fermix Formal — Fermix 内存安全 Lean 4 形式化元理论仓库

[![Secret and layout gate](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml)
[![Lean 4 CI](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml)
[![Independent kernel (nanoda)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml)
[![License: Apache-2.0 WITH LLVM-exception OR MulanPSL-2.0](https://img.shields.io/badge/License-Apache--2.0%20WITH%20LLVM--exception%20OR%20MulanPSL--2.0-blue.svg)](LICENSE-MULAN)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25446058.svg)](https://doi.org/10.5281/zenodo.25446058)

基于零外部依赖 **Lean v4.36.0** 构建的 [Fermix](https://github.com/fermix-lang/fermix) 编程语言
内存安全、零数据竞争并发与静态契约可靠性（Soundness）机器校验形式化仓库（对齐
`fermix v1.0.0-beta.1`、`ABI 1.0.0-beta.2`（`FMX1`）、`SPEC.md` 与 ADR-01 至 ADR-13）。

> **核心定位**：把“Fermix 如何做到无 `'a` 生命周期标注的严格内存安全”用 Lean 4 内核定理讲透，
> 同时用**机器校验反例（Counterexample Witnesses）**精准暴露当前 Stage-0 / Stage-1 编译器
> 实现中尚未闭环的缺口，直接反哺隔壁 `fermix-lang/fermix` 的编译器加固路线图
> （详见 [docs/ROADMAP.zh-CN.md](docs/ROADMAP.zh-CN.md) · [English](docs/ROADMAP.md)）。

---

## 命题与证明分离（Comparator 架构）与三重内核校验

本仓库遵循严格的科研级形式化治理规范（详见 [AGENTS.md](AGENTS.md)）：

1. **命题与证明严格分离**：
   - [Challenge.lean](Challenge.lean)：**全仓唯一允许出现 `sorry` 的文件**，仅声明核心定义与对外承诺的 33 条定理签名，供人工或自动工具独立审计命题本身。
   - [Solution.lean](Solution.lean)（经 [FermixFormal/Basic.lean](FermixFormal/Basic.lean)）：正式证明入口，零 `sorry`、零自定义 `axiom`。
   - [SpecCheck.lean](SpecCheck.lean)：只读机械锁，用 `rfl` 锁死核心定义、用 `exact` 锁死定理签名、用 `decide` 锁死具体反例与锚点。
   - [AuditAxioms.lean](AuditAxioms.lean)：对每个核心定理执行 `#print axioms` 审计，严格限定公理集合为 `{propext, Quot.sound, Classical.choice}`（禁止 `sorryAx` 与 `native_decide`）。
2. **三重内核验证**：
   - Lean 4 主内核（`lake build -KwarningAsError=true`）
   - 独立工具链内核重放（`leanchecker` 逐模块校验）
   - 独立 Rust 内核复核（[.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml) 运行 `lean4export` + `nanoda_bin`）
3. **SSOT 双向强联动**：[scripts/verify_ssot.py](scripts/verify_ssot.py) 与 [scripts/check_no_secrets.py](scripts/check_no_secrets.py) 机械校验工具链版本、模块清单、Comparator 清单、CI 动作 40 位（SHA-1）/ 64 位（SHA-256）SHA 锁与仓库链接。

---

## 已验证的核心形式化模块（39 个模块、889 条定理（810 条公有 / 79 条私有辅助）/ 745 个定义、780 条 `#print axioms` 审计项，`Lean v4.36.0`，零 `sorry`，零自定义公理）

| 模块 | 形式化支柱 | 核心定理与已证编译器缺口反例 |
| :--- | :--- | :--- |
| [FermixFormal/Types.lean](FermixFormal/Types.lean) | 结构化 `Send` 与 `Drop`（ADR-01 / ADR-12） | `send_no_raw_ptr`；**缺口 #4 反例** `enum_raw_ptr_not_send`（曾暴露 Stage-1 遗漏 `enum` 裸指针载荷，已于 `fermix` PR #42 / `d72a325` **闭环**） |
| [FermixFormal/MVS.lean](FermixFormal/MVS.lean) | MVS 独占律、流敏感 `sink` 与 LIFO `Drop` | `exclusivity_forbids_rw_and_ww_alias`、`sink_flow_soundness`、`lifo_drop_sound`；**缺口 #1 反例** `stage1_inout_only_misses_rw_alias`（`f(inout x, x)`）与 **缺口 #2 反例** `single_pass_while_unsound_witness`（`while` 循环体内 `sink` 外层变量）（均已于 `fermix` PR #42 / `d72a325` **闭环**） |
| [FermixFormal/Interval.lean](FermixFormal/Interval.lean) | `BitVec 64`（`-fwrapv`）区间域、显式溢出算术与双轨 `where`（ADR-04 / 12 / 13，F1） | `bit_and_nonneg_sound`、`bit_and_bounds_elim`、`bit_and_interval_sound`、`bit_or_nonneg_sound`、`bit_xor_nonneg_sound`、`add_wrap_sound`、`sub_wrap_sound`、`mul_wrap_sound`、`neg_wrap_sound`、`checked_*_spec`、`saturating_*_spec`、`eval_cmp_sound`、`unsigned_sub_const_sound`、`unsigned_sub_const_shifted_of_ge`、`unsigned_sub_const_top_of_lt`、`unsigned_sub_underflow_bug8_witness`；**缺口 #5 / 路线图 G3 反例** `unbounded_add_unsound_under_fwrapv`（`I64_MAX + 1` 回绕为负；Stage-0 `interval.rs` 已于 `fermix` PR #37 / `4934c72` **闭环**，Stage-1 区间域移植**待办**） |
| [FermixFormal/Capabilities.lean](FermixFormal/Capabilities.lean) | 传递式 `using(...)`、多能力 `raw(S)`、裸指针/MMIO 隔离与零数据竞争并发（ADR-09 / 12，F2） | `capability_confinement`、`main_lacks_privileged_caps`、`multi_cap_confinement`、`pure_safe_no_raw_ptr_or_mmio`、`send_sink_preserves_disjoint_ownership`、`disjoint_owned_no_cross_thread_alias` |
| [FermixFormal/CapAttenuation.lean](FermixFormal/CapAttenuation.lean) | 单调能力衰减格（`C = Perm × Scope`）与核心后量子/混合签名准入门控（`fermix#209`，ABI `1.0.0-beta.2` `FMX1`） | `attenuate_le_parent`、`attenuateChain_le_parent`、`attenuateChain_untrusted_asm_collapse`、`attenuateChain_untrusted_asm_strips_all_privileged`、`scope_inter_cross_guest`、`attenuate_cross_guest_request_none`、`attenuate_cross_guest_ceiling_none`、`ceiling_fail_closed_bot`、`attenuate_invalid_sig_eq_bot`、`attenuate_rejected_or_unsigned_eq_bot`、`ceiling_perm_reserved_clear`、`attenuate_perm_reserved_clear`、`classifySigAlg_0103`、`classifySigAlg_unassigned_fail_closed`、`classifyHashAlg_reserved_fail_closed`、`algHashCompatible_0005_01`、`algHashCompatible_0004_02`、`ceiling_incompatible_alg_hash_bot`、`attenuate_incompatible_alg_hash_eq_bot`、`algHash_0005_01_fail_closed_witness`、`algHash_0004_02_fail_closed_witness`、`attenuate_ring0_bridge_isolated`、`attenuate_legacy_classical_no_ring0_bridge`、`attenuate_extension_non_core_no_ring0_bridge`、`attenuate_rejected_or_unsigned_no_ring0_bridge`、`coreHybrid_kernel_eligible_witness`、`extensionNonCore_rejected_for_ring0_witness`、`multihop_raw_asm_taint_witness`、`cross_guest_isolation_witness` |
| [FermixFormal/Projection.lean](FermixFormal/Projection.lean) | 非逃逸 `subscript`/`yield` 双层词法域（ADR-03） | `projected_cannot_escape`、`yield_mode_consistent`、`projection_never_dangles` |
| [FermixFormal/Generics.lean](FermixFormal/Generics.lean) | 定义点泛型约束健全性（ADR-02，F3） | `definition_site_generic_soundness` |
| [FermixFormal/ResilientABI.lean](FermixFormal/ResilientABI.lean) | `"FMX1"` 弹性结构体 VWT 布局演进与析构安全（`ABI 1.0.0-beta.2`，ADR-01，F3） | `vwt_evolution_field_access_safe`、`vwt_evolution_destructor_safe`、`vwt_reorder_and_add_field_safe`、`vwt_phase0_zero_padding_layout`、`vwt_phase0_hardened_iff`（对齐 `fermix#138` Phase 0 `abi_minor` + `proof_alg` + 零初始化 `reserved[2]`） |
| [FermixFormal/PwtMonotonicPrefix.lean](FermixFormal/PwtMonotonicPrefix.lean) | `"FMX1"` 单调前缀协议见证表（PWT）零填充布局、子类型演进与默认回退派发（`fermix#138` Phase 1 P4） | `pwt_header_zero_padding_layout`、`pwt_slot_in_bounds_iff`、`prefixSub_refl`、`prefixSub_trans`、`prefixSub_preserves_slot`、`prefixSub_append_valid`、`pwt_dispatch_sound`、`pwt_hot_upgrade_v1_0_to_v1_1_witness` |
| [FermixFormal/ResilientGenericStride.lean](FermixFormal/ResilientGenericStride.lean) | 显式 `@export` 弹性泛型 VWT 步长对齐、元素槽互不重叠、容量边界安全与三字句柄布局不变性（`fermix#138` Phase 2 G3） | `alignedStride_spec`、`elem_slots_disjoint`、`elem_slots_no_shared_byte`、`capacity_bounded_index_safe`、`generic_buf_handle_lp64_zero_padding`、`generic_buf_handle_layout_invariant`、`resilient_t_v1_0_to_v1_1_witness`、`naive_raw_size_stride_misaligned_witness` |
| [FermixFormal/EmitLean.lean](FermixFormal/EmitLean.lean) | `fermix1 emit-lean` 静态契约证明义务导出契约（`fmx-lean-v1`，F4） | `emit_lean_discharge_sound`、`emit_lean_proven_implies_obligation_holds`、`emit_lean_unknown_needs_export`（[docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md)、[scripts/verify_emitted_lean.py](scripts/verify_emitted_lean.py)） |
| [FermixFormal/CapKernelBridge.lean](FermixFormal/CapKernelBridge.lean) | `fmx-lean-v2` 实现级形式化桥接（`bridge/cap_kernel.fmx`，`fermix-os#11` 纯能力内核） | `cap_attenuate_monotonic`、`cap_verify_mul_overflow_safe`、`cap_verify_ok_sound`、`cap_derive_no_escalation` （由 [bridge/fmx_to_lean.py](bridge/fmx_to_lean.py) 1:1 机械同步，[bridge/verify_bridge.py](bridge/verify_bridge.py) 跑通 2 万组 Lean 4 ↔ C99 差分预言机，契约见 [docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md)） |
| [FermixFormal/Atomics.lean](FermixFormal/Atomics.lean) | 弱内存序原子操作（`fermix#32`）与多核 SMP 吊销 | `release_acquire_syncs_with`、`release_acquire_observes_at_least`、`smp_revocation_forbids_stale_ok`、反例 `relaxed_lacks_release_sync_witness` |
| [FermixFormal/Closures.lean](FermixFormal/Closures.lean) | 非逃逸词法闭包（`fermix#35` E2） | `closure_cannot_escape_captured_scope`、`closure_captures_respect_exclusivity` |
| [FermixFormal/OsKernel.lean](FermixFormal/OsKernel.lean) | `fermix-os` 核心内核子系统（`vmm.fmx`、`spsc.fmx`、`pmm.fmx`） | `vmm_wx_invariant`、`vmm_rwx_rejected`、`vmm_user_rwx_rejected`、`vmm_all_nine_modes_exact`、`vmm_kernel_modes_no_user`、`vmm_user_modes_set_user`、`vmm_mmio_sets_pcd_pwt_nx`、`host_bridge_ambient_root_rejected`、`host_bridge_cross_guest_channel_denied`、`host_bridge_authorized_owner`、`host_bridge_authorizes_scope_subset`、`spsc_mask_in_bounds`、`spsc_push_preserves_bound`、`spsc_pop_preserves_bound`、`pmm_alloc_disjoint` |
| [FermixFormal/PackageDeps.lean](FermixFormal/PackageDeps.lean) | 包依赖图 DAG 无环性、40/64 位 SHA 锁文件固定与传递性供应链能力隔离 | `dep_graph_acyclic`、`supply_chain_cap_confinement`、`zero_cap_dep_cannot_exfiltrate`、`transitive_deps_sha_pinned`、`ambient_dep_poisoning_witness` |
| [FermixFormal/FCoreBCE.lean](FermixFormal/FCoreBCE.lean) | Stage-1 F-Core 批量切片防溢出检查、支配守卫 BCE、统一 F-Core IR 后端一致性与零字节 ghost/observe 擦除（`fermix#85`、`fermix#93`） | `bulk_slice_guard_overflow_free`、`naive_bulk_slice_wraparound_witness_u64`、`naive_bulk_slice_wraparound_witness_i64`、`dominated_guard_bce_loop_equiv`、`early_exit_guard_implies_bce`、`fcore_bce_implies_lean_obligation`、`ghost_erasure_zero_byte_sound` |
| [FermixFormal/VerifiedLowering.lean](FermixFormal/VerifiedLowering.lean) | 第一阶段验证降级与翻译校验（`defer` / `errdefer`、`@builtin`、`sinkReinit`、循环 `break`/`continue` `defer`，`fermix#112`） | `lower_is_defer_free`、`lower_defer_preserves_semantics`、`lower_preserves_builtin_print`、`lower_preserves_sink_reinit`、`lifo_nested_defer_errdefer_retErr`、`lifo_nested_defer_errdefer_retOk`、`lowerLoopIter_preserves_semantics`、`lowerLoop_preserves_trace`、`loop_defer_lifo_on_continue_and_break`、反例 `buggy_drop_builtin_defer_unsound_witness` 与 `buggy_skip_loop_defer_on_continue_break_unsound_witness` |
| [FermixFormal/TranslationValidator.lean](FermixFormal/TranslationValidator.lean) | 第二阶段 / 第三阶段（Phase 3b）可执行翻译校验器（`fmx-tv`、`fmx-tv-v1` + `fmx-tv-v2` `drop`/`bce`/`cursor-bce`，`fermix#106`、`fermix#102`） | `validateWitness_*`（`fmx-tv-v1`）、`validateDropWitness_*`（`drop`）、`validateBceWitness_*`（`bce`）、`validateCursorBceWitness_sound`、`validateCursorBceWitness_complete`、`validateCursorBceWitness_rejects_elided_oob_load_u64_le`、`validateCursorBceWitness_rejects_violated_guard`（可执行 CLI `lake exe fmx-tv` 位于 [TvCli.lean](TvCli.lean)，JSON 见证规范见 [docs/TRANSLATION_VALIDATION_SCHEMA.md](docs/TRANSLATION_VALIDATION_SCHEMA.md)） |
| [FermixFormal/VerifiedDropBceLowering.lean](FermixFormal/VerifiedDropBceLowering.lean) | 第三阶段（Phase 3a）自动 `Drop` 标志（`_fmx_drop_<x>`）、结构体字段覆写先析构后写入与区间支配守卫 BCE 验证降级（`fermix#106`、`fermix#112`） | `dropFlag_lowering_preserves_trace`、`dropFlag_unwind_cleared_zero`、`dropFlag_unwind_at_most_once`、`dropFlag_no_double_drop`、`dropFlag_overwrite_drops_old_once`、`dropFlag_cond_move_then_overwrite`、`dropFlag_lifo_order`、`bce_checked_loop_eq_unchecked_of_le`、`bce_unchecked_loop_zero_traps_zero_oob`、`bce_guarded_loop_preserves_semantics`、`lowerBce_preserves_semantics`、`fieldDrop_lowering_preserves_trace`、`struct_field_overwrite_drop_before_write_sound`、反例 `bce_unguarded_lowering_unsound_witness` 与 `buggy_direct_field_overwrite_leaks_old_value_witness` |
| [FermixFormal/DynamicCursorBce.lean](FermixFormal/DynamicCursorBce.lean) | 动态游标守卫 BCE 传播与定宽小端加载/野拷贝内建（`@load_u16_le`、`@load_u32_le`、`@load_u64_le`、`@copy_8`、`@copy_16`，`fermix#102`） | `cursor_guard_offset_in_bounds`、`cursor_guard_bce_read_equiv`、`cursor_guard_advance_preserves`、`load_u16_le_sound`、`load_u32_le_sound`、`load_u64_le_sound`、`copy_8_sound`、`copy_16_sound`、`lz4_hot_loop_discharges_all_intrinsics` 及 4 条越界反例见证（`cursor_guard_violated_oob_witness`、`cursor_offset_exceeds_margin_oob_witness`、`load_le_violated_guard_oob_witness`、`wildcopy_violated_guard_oob_witness`） |
| [FermixFormal/CfgDataflow.lean](FermixFormal/CfgDataflow.lean) | 第五波 CFG 基本块抽象解释健全性（`fmx-tv-v3` `kind: "cfg"`，`fermix#113` F3） | `MoveLat`（2 位按位或）与 `InitLat`（`UninitBuf`）半格定律、`stepOpAbs_sound`、`stepOpsAbs_sound`、`cfg_block_sound`、`cfg_postfixpoint_sound`、`cfg_dead_edge_pruned`、`validateCfgWitness_sound` 及 `E1002`/`E3001`/非法边反例 |
| [FermixFormal/CoreIrLowering.lean](FermixFormal/CoreIrLowering.lean) | 第五波与第九波全函数 Surface HIR → Core-IR 及扁平二元 `CORE_BRANCH` 降级健全性（`fmx-tv-v3` `kind: "core-ir"`，`fermix#113` F1、`fermix#124` A3） | `match_enum_lowering_no_stuck`、`try_catch_errdefer_lifo_sound`、`closure_env_capture_sound`、`monomorph_topo_acyclic`、`monomorph_instance_unique`、`validateCoreIrWitness_sound`、`erase_branch_kind_tags_preserves_semantics`、`flatten_surf_branch_preserves_semantics`（`if`/`match`/`catch =>` 扁平化为统一 `CORE_BRANCH` + `CORE_BIND`）及 5 条反例见证 |
| [FermixFormal/C23Refinement.lean](FermixFormal/C23Refinement.lean) | 第六波 Core-IR → 受限 C23 子集操作语义、语义精化与无 UB 证明（`fmx-tv-v3` `kind: "c23-refinement"`，`fermix#113` F2） | `wrapv_add_refines_core_bv64`、`wrapv_sub_refines_core_bv64`、`wrapv_mul_refines_core_bv64`、`memcpy_fixed_alignment_free_ub_free`、`stack_frame_lifetime_ub_free`、`validateC23Function_sound`、`validateC23Witness_sound` 及 5 条 UB 反例见证 |
| [FermixFormal/FlattenAudit.lean](FermixFormal/FlattenAudit.lean) | 第七波零成本抽象形式化审计（`fmx-tv-v3` `kind: "flatten-audit"`，`fermix#120` Z1） | `EscapeState` 半格定律、`no_escape_sroa_eligible`、`disjoint_aliasing_vectorizable`、`direct_calls_inlinable`、`no_top_interval_scev_bounded`、`pure_no_assert_reorderable`、`validateFlattenFn_sound`、`validateFlattenWitness_sound`、`unsigned_sub_guarded_preserves_flatten_bce`、`unsigned_sub_unguarded_forces_top_forbids_bce`、`validateFlattenFn_rejects_unguarded_unsigned_sub` 及 7 条阻断器反例见证 |
| [FermixFormal/BorrowSlice.lean](FermixFormal/BorrowSlice.lean) | 第八波与第九波显式只读借用 `in`、非逃逸 `Slice` MVS 语义与 `fmx-tv-v3` 见证校验器（`kind: "borrow-slice"`，`fermix#124` A1/A2） | `in_borrow_shared_read_sound`、`in_borrow_zero_copy_no_escape`、`inout_in_alias_rejected`、`in_borrow_mutation_rejected`、`mut_slice_overlap_rejected`、`slice_escape_rejected`、`slice_inbounds_safe`、`validateBorrowSliceWitness_sound` 及 5 条校验反例 |
| [FermixFormal/SourceCrossCheck.lean](FermixFormal/SourceCrossCheck.lean) | 第十一波独立 `.fmx`/`.c` 源码交叉校验器与动态下界零拷贝子切片健全性（将 `emit_tv.fmx` 移出 TCB） | `source_cross_check_sound`、`c_body_trap_free_sound`、`flatten_set_bijection_sound`、`subslice_bounds_no_underflow`、`subslice_offset_in_bounds`、`subslice_empty_one_past_end_safe`、`subslice_preserves_flatten_safety`、`source_cross_check_unsigned_sub_sound`（`fermix-formal#26` 无符号减法索引 `arr[x - k]` 支配下界审计）及 10 条内核认证正反例 |
| [FermixFormal/BackendTV.lean](FermixFormal/BackendTV.lean) | 实验性原生后端翻译校验（`BitVec 64` 精确机器语义、栈溢出槽、RTL 降级、窥孔优化与叶函数帧指针省略，`fermix#121`，ADR-F04） | `lower_rtl_to_mach_sound`、`regalloc_injective_sound`、`leaf_omit_fp_sound`、`mach_spill_reload_elim_sound`、`lea_rr_fusion_sound`、`lea_ri_fusion_sound`、`rtl_const_fold_*`、`rtl_alg_*`、`rtl_dce_pure_def`、`rtl_strength_reduce_shl` |
| [FermixFormal/FCoreV2.lean](FermixFormal/FCoreV2.lean) | F-Core v2 规范四表结构、`LAYOUT_OPAQUE_VWT` 不变性、显式 `Expr`/`Load`/`Store` 语义与 `E6002` SIMD ABI 边界禁止（`fermix#167`） | `opaque_vwt_hides_internal_offsets`、`resilient_layout_evolution_preserves_handle`、`frozen_layout_fields_disjoint_and_aligned`、`fcore_v2_expr_eval_deterministic`、`fcore_v2_load_store_sound`、`simd_byval_abi_rejected_e6002` |
| [FermixFormal/E2AnfExclusivity.lean](FermixFormal/E2AnfExclusivity.lean) | E2 后缀 `.inout.` / `.sink.` 左到右 ANF 绑定去糖等价性、独占借用与单次移动排他性（`fermix#177`） | `suffix_resolve_eq_prefix`、`suffix_anf_equiv_prefix_anf`、`anfDesugar_bindings_left_to_right`、`suffix_exclusive_iff_prefix`、`suffix_inout_no_alias_conflict`、`suffix_sink_move_sequence_eq_prefix`、`suffix_sink_no_double_free`、`suffix_sink_repeated_move_rejected`、`suffix_inout_alias_rejected_witness` |
| [FermixFormal/SimdVec.lean](FermixFormal/SimdVec.lean) | 基数无关 `Simd[T, N]`（`Fin n → BitVec w`）、2 的幂分块 + 标量尾部降级等价性、标量广播（`splat`）与整数 `reduce_add` 等价性及 `@cpu_has(Avx2)` 能力消解（`fermix#167`、`fermix#98a`） | `pow2_chunk_plus_tail_partition`、`chunk_tail_map_equiv`、`chunk_tail_core_ops_equiv`、`chunk_tail_splat_mul_equiv`、`chunkTailReduceAdd_lower`、`non_pow2_vec3_k4_witness`、`non_pow2_vec5_k4_witness`、`non_pow2_vec9_k8_witness`、`non_pow2_vec27_k8_witness`、`cpu_has_cap_discharge_sound`、`if_cpu_has_avx2_discharges_then_branch` |
| [FermixFormal/FCoreV2Lowering.lean](FermixFormal/FCoreV2Lowering.lean) | F-Core v2 显式 `Expr`/`Load`/`Store` → C23/N1 降级健全性、受保护 `vector_size`（`__SSE2__`/`__AVX__`）与标量回退等价性及运行时 `@cpu_has(Avx2)` 分支能力消解（`fermix#167` Phase 2.2） | `lowerExpr_sound`、`lowerV2Stmt_sound`、`lower_store_load_roundtrip`、`lower_non_aliasing_store_load_preserves`、`simd_multistep_chunk_tail_equiv`、`selectVectorTier_legal`、`guarded_vector_size_equiv_scalar`、`guarded_vector_size_target_independent`、`cap_confined_implies_no_trap`、`cpu_has_branch_confinement_and_equiv`、`cpu_has_simd_dispatch_equiv`、反例 `unguarded_vector_size_mismatch_witness` 与 `unguarded_avx2_call_violates_confinement_witness` |
| [FermixFormal/FCoreV2C23Bridge.lean](FermixFormal/FCoreV2C23Bridge.lean) | 端到端 F-Core v2 → 受限 C23 `-fwrapv` 语义精化、`LAYOUT_OPAQUE_VWT` ABI 桥接与 `Simd[T, N]` 无 UB 证明（`fermix#167` Phase 2.3） | `fcore_v2_expr_wrapv_refines_c23`、`expr_v2_lowering_c23_wrapv_bridge`、`v2_load_store_c23_ub_free`、`resilient_v2_c23_abi_safe`、`simd_v2_c23_refines_ub_free`、`fcore_v2_to_c23_e2e_sound`、反例 `unguarded_signed_overflow_without_wrapv_ub_witness`、`exposing_resilient_offsets_breaks_abi_witness` 与 `unaligned_raw_deref_c23_ub_witness` |
| [FermixFormal/FCoreV2PureExprAnf.lean](FermixFormal/FCoreV2PureExprAnf.lean) | 纯标量比较与逻辑非子集（`fc2_expr_is_pure_scalar`）的 C23 `-fwrapv` 精化及显式 ANF 顺序化健全性证明 | `fcore_v2_pure_expr_eval_deterministic`、`evalPureExpr_embedExpr`、`pure_scalar_classifier_excludes_effectful_ops`、`pure_expr_wrapv_refines_c23`、`pure_cmp_produces_canonical_bool`、`pure_cmp_lognot_c23_ub_free_witness`、`anf_lowering_preserves_l2r_and_mem`、反例 `unordered_c_binop_violates_determinism_witness` |
| [FermixFormal/NativeX86Lowering.lean](FermixFormal/NativeX86Lowering.lean) | N1/N4 原生 x86_64 后端不变量：SysV 16 字节栈帧对齐、被调用者保存寄存器恢复、活跃区间分配与 F-Core v2 降级 | `frameBytes_mod16`、`prologue_preserves_16b_alignment`、`prologue_epilogue_rsp_roundtrip`、`callee_saved_restore`、`caller_saved_preserved`、`live_interval_allocation_disjoint_at`、`compileExpr_preserves`、`compileCond_branch_equiv` |
| [FermixFormal/SimdPow2TailEquiv.lean](FermixFormal/SimdPow2TailEquiv.lean) | 最大 2 次幂向量分块 + 标量尾 `Simd[T, N]` 等价性（`1 ≤ N ≤ 64`）、标量广播 / 整数 `reduce_add` 等价性与完备 `E6002` ABI 边界拒绝 | `maxPow2BlockWidth_legal`、`maxPow2BlockWidth_pos_and_le`、`maxPow2BlockWidth_greatest`、`max_pow2_chunk_tail_unary_equiv`、`max_pow2_chunk_tail_binary_equiv`、`max_pow2_chunk_tail_core_ops_equiv`、`max_pow2_chunk_tail_splat_mul_equiv`、`max_pow2_chunk_tail_reduce_add_equiv`、`max_pow2_broadcast_reduce_pipeline_equiv`、`non_pow2_max_chunk_count_witness`、`max_pow2_vec7_witness`、`max_pow2_vec31_witness`、`max_pow2_reduce_add_vec7_witness`、`max_pow2_reduce_add_vec31_witness`、`e6002_fn_abi_iff_violation`、`e6002_resilient_field_iff_violation`、`e6002_ok_implies_no_violation`、`e6002_complete_boundary_witness` |
| [FermixFormal/Elf64Wx.lean](FermixFormal/Elf64Wx.lean) | 原生 ELF64 多段 `PT_LOAD`（`R-X` / `R--` / `RW-`）页对齐、严格 `!(W && X)` W^X 与虚拟地址区间无重叠不变量（`fermix#178`） | `mkRx_wx_safe`、`mkRo_wx_safe`、`mkRw_wx_safe`、`mkRwx_violates_wx`、`isCanonicalPerm_wx_safe`、`checkWxAll_sound`、`checkPageAligned_sound`、`checkNonOverlapping_sound`、`NonOverlapping.disjoint_getElem`、`elf64_wx_invariant`、`elf64_segments_disjoint`、`elf64_segments_page_aligned`、`exampleSegments_wx_and_disjoint`、`rwx_segment_rejected`、`overlapping_segments_rejected` |
| [FermixFormal/WheelInvariants.lean](FermixFormal/WheelInvariants.lean) | X25519 恒定时间无分支 `cswap` 代数与静态节点池区间树 `max_end` 不变量 | `bitMask_false`、`bitMask_true`、`cswap_zero_identity`、`cswap_one_swap`、`cswap_involution`、`subtree_max_end_upper_bound`、`reachable_interval_hi_le_maxEnd`、`pruned_subtree_no_overlap`、`query_sound`、`query_complete`、`query_sound_and_complete`、`interval_pool_concrete_witness` |
| [FermixFormal/DagArena.lean](FermixFormal/DagArena.lean) | 只追加 DAG Arena 严格拓扑序、无环性与哈希驻留（Hash-Consing）规范句柄唯一性 | `reaches_lt_of_topoOrdered`、`acyclic_of_topoOrdered`、`no_self_loop_of_topoOrdered`、`no_two_cycle_of_topoOrdered`、`reaches_asymm_of_topoOrdered`、`find?_sound`、`find?_complete`、`intern_hit_unchanged`、`intern_preserves_get?`、`intern_idempotent`、`intern_canonical_unique`、`intern_preserves_wellFormed`、`intern_preserves_acyclic`、`dagArena_concrete_witness` |
| [FermixFormal/Basic.lean](FermixFormal/Basic.lean) | Comparator 汇总导出层 | 零 `sorry` 导出全部 33 条对齐 [Challenge.lean](Challenge.lean) 的顶层定理 |

---

## 本地一键验证

需要 Lean `v4.36.0`（`elan` 自动按 [lean-toolchain](lean-toolchain) 切换）与 Python 3：

```bash
git config core.hooksPath .githooks
python3 scripts/check_no_secrets.py --tree
python3 scripts/verify_ssot.py
lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck
lake build Challenge
python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice
lake env leanchecker FermixFormalCore
lake exe fmx-tv --self-test
```

## 开源协议

本项目采用双协议发布：Apache License 2.0（含 LLVM-exception，[LICENSE](LICENSE)）或木兰宽松许可证第 2 版（[LICENSE-MULAN](LICENSE-MULAN)）。

## 商标政策

Fermix 名称与标识的使用请遵守 [Fermix 商标政策](https://github.com/fermix-lang/.github/blob/main/TRADEMARK.md)。
