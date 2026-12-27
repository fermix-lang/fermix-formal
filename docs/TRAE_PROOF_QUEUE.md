<h3>English | <a href="#简体中文">简体中文</a></h3>

# Trae Slot 1 — Locked Mathematical Proof Queue

> **ANTI-DEGENERATION RULE (READ-ONLY SPEC):**
> `specs/TraeProofQueue.lean` is **READ-ONLY** for Trae proof PRs. Do **NOT** weaken, rename,
> reorder, or edit any `stmt_*` definition in `specs/TraeProofQueue.lean`.
> Every proof PR must:
> 1. Prove the exact statement inside the target `FermixFormal/*.lean` module with **zero**
>    `sorry`, `admit`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`,
>    `partial def`, custom `axiom`, or bare `rfl` headline proofs.
> 2. Include **1 positive satisfiability witness** AND **1 destructive negative counterexample**.
> 3. Lock the proved theorem verbatim against `FermixFormal.TraeProofQueue.stmt_*` in `SpecCheck.lean`.
> 4. Atomically sync `AuditAxioms.lean`, `SpecCheck.lean`, `tools/audit_inventory.py`,
>    `tests/test_audit_inventory.py`, `README.md`, `README.zh-CN.md`, `docs/ROADMAP.md`,
>    `docs/ROADMAP.zh-CN.md`, and `formalization.yaml`.

| Priority | Locked Statement (`specs/TraeProofQueue.lean`) | Target Module | Status |
| :--- | :--- | :--- | :--- |
| P0-1 | `stmt_fcore_v2_pipeline_full_arith_e2e_sound` | `FermixFormal/VerifiedPipeline.lean` | Open |
| P0-2 | `stmt_cap_confinement_indirect_call_sound` | `FermixFormal/Capabilities.lean` | Open |
| P0-3 | `stmt_send_sink_interleaving_disjoint_sound` | `FermixFormal/Capabilities.lean` | Open |
| P0-4 | `stmt_pure_eval_no_raw_ptr_or_mmio_sound` | `FermixFormal/Capabilities.lean` | Open |
| P1-1 | `stmt_vwt_pad_zero_cold_reject_sound` | `FermixFormal/ResilientABI.lean` | Open |
| P1-2 | `stmt_born_frozen_resilient_chain_immutable` | `FermixFormal/ResilientABI.lean` | Open |
| P1-3 | `stmt_bitset_valid_mask_guard_sound` | `FermixFormal/ResilientABI.lean` | Open |
| P2-1 | `stmt_fmx_str_view_bounds_sound` | `FermixFormal/ResilientABI.lean` | Open |

---

<h2 id="简体中文">简体中文</h2>

> **反退化铁律（只读规格）：**
> `specs/TraeProofQueue.lean` 对 Trae **严格只读**，严禁修改、弱化、删除或重命名其中任何 `stmt_*` 签名。
> 每个证明 PR 必须满足：
> 1. 在对应 `FermixFormal/*.lean` 中零 `sorry` / `admit` / `native_decide` / `unsafe` / `@[implemented_by]` / `@[extern]` / `partial def` / 自定义 `axiom` / 裸 `rfl` 证明；
> 2. 配齐 **1 条正例证人** + **1 条破坏性负例**；
> 3. 在 `SpecCheck.lean` 中用 `example` 原样对齐 `FermixFormal.TraeProofQueue.stmt_*`；
> 4. 原子同步 `AuditAxioms.lean`、`SpecCheck.lean`、`tools/audit_inventory.py`、`tests/test_audit_inventory.py`、`README*.md`、`docs/ROADMAP*.md`、`formalization.yaml`。

按表格优先级 `P0-1 → P0-2 → P0-3 → P0-4 → P1-1 → P1-2 → P1-3 → P2-1` 逐单开小 PR 推进。
