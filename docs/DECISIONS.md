# Architecture Decisions (`fermix-formal`)

> **Note / 说明** *(last synced at commit `b0ca336` / 最后同步基线：`b0ca336`)*: The implementation covered by this document is evolving rapidly; the source code in this repository is the source of truth.  
> 文件涉及的相关代码正在快速演化中，一切以仓库内的实际代码为准。

## ADR-F01: Zero External Lean Dependencies (Pure Lean 4.36.0 Standard Library)

- **Decision:** Keep `fermix-formal` strictly free of Mathlib or third-party Lake dependencies,
  building solely on Lean `v4.36.0` (`Init` / `Std`).
- **Rationale:**
  1. Full builds, `leanchecker` replay, and `nanoda` independent Rust kernel verification finish
     in seconds rather than tens of minutes.
  2. Every proof module can be loaded directly into lightweight browser Lean IDEs without
     fetching multi-gigabyte `.olean` caches.
  3. Zero external dependencies minimizes the Trusted Computing Base (TCB).

## ADR-F02: Read-Only `SpecCheck` & Two-Layer Environment/Kernel Verification

- **Decision:** Keep the zero-`sorry` implementation ([Solution.lean](../Solution.lean) →
  [FermixFormal/Basic.lean](../FermixFormal/Basic.lean)) backed by read-only
  `rfl`/`exact`/`decide` locks in [SpecCheck.lean](../SpecCheck.lean), full-environment Layer 1
  hygiene auditing in [AuditEnv.lean](../AuditEnv.lean) (replacing the retired `Challenge.lean` /
  `comparator.json` / `AuditAxioms.lean` files), Layer 2 independent replay (`leanchecker` and
  `nanoda`), and bidirectional SSOT gating in [scripts/verify_ssot.py](../scripts/verify_ssot.py).
- **Rationale:** Prevents accidental or agent-induced weakening of theorem statements while
  discharging proofs, catches `partial`/`opaque`/`unsafe`/`@[implemented_by]`/`@[extern]` bypasses
  in-process, and enforces the strict axiom whitelist out-of-process in `nanoda`.

## ADR-F03: Formalizing Compiler Gaps as Machine-Checked Counterexample Witnesses

- **Decision:** Whenever the formal metatheory identifies a divergence in `fermix-lang/fermix`'s
  Stage-0 or Stage-1 compiler, record it both as a machine-checked counterexample theorem in
  `FermixFormal/*` and as a tracked work item in [docs/ROADMAP.md](ROADMAP.md) and
  `fermix-lang/fermix` Issues.
- **Rationale:** Turns formal verification from a post-hoc paper exercise into an active
  engineering driver for hardening Fermix's self-hosted compiler.

## ADR-F04: Single-Repository Formal Proof Ownership Redline

- **Decision:** All hand-written Lean 4 proofs and formal metatheory for the Fermix project MUST
  live exclusively in `fermix-lang/fermix-formal`. The compiler repository
  `fermix-lang/fermix` MUST NOT contain hand-authored `.lean` proof files or local proof
  workarounds; any metatheory or backend-translation verification theorem must be admitted here,
  audited by `AuditEnv.lean` and `SpecCheck.lean`, and replayed by both `leanchecker` and the
  independent Rust kernel `nanoda`.
- **Rationale:**
  1. A single proof repository preserves one Trusted Computing Base (TCB), one comparator
     statement surface, and one SSOT inventory for module/theorem/axiom counts.
  2. Prevents unverified "shadow proofs" and statement weakening from drifting into the compiler
     repository outside CI axiom and kernel gates.
  3. Keeps `fermix-lang/fermix` free of Lean toolchain dependencies (ADR-F01 / compiler ADR-05) while
     still allowing compiler-generated `fmx-lean-v1` proof obligations to be discharged and
     checked here (see [EMIT_LEAN_CONTRACT.md](EMIT_LEAN_CONTRACT.md)).
- **Enforcement:** `scripts/verify_ssot.py` ties every `FermixFormal/*.lean` module to
  `FermixFormalCore.lean`, `AuditEnv.lean`, `SpecCheck.lean`, both READMEs, and
  `formalization.yaml`; PR review rejects any proposal to host proofs in `fermix-lang/fermix`.
