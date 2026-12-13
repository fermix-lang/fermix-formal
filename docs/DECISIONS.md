# Architecture Decisions (`fermix-formal`)

## ADR-F01: Zero External Lean Dependencies (Pure Lean 4.36.0 Standard Library)

- **Decision:** Keep `fermix-formal` strictly free of Mathlib or third-party Lake dependencies,
  building solely on Lean `v4.36.0` (`Init` / `Std`).
- **Rationale:**
  1. Full builds, `leanchecker` replay, and `nanoda` independent Rust kernel verification finish
     in seconds rather than tens of minutes.
  2. Every proof module can be loaded directly into lightweight browser Lean IDEs without
     fetching multi-gigabyte `.olean` caches.
  3. Zero external dependencies minimizes the Trusted Computing Base (TCB).

## ADR-F02: Comparator Challenge–Solution Separation & Read-Only `SpecCheck`

- **Decision:** Separate the standalone statement surface ([Challenge.lean](../Challenge.lean), the
  only file permitted to contain `sorry`) from the zero-`sorry` implementation
  ([Solution.lean](../Solution.lean) → [FermixFormal/Basic.lean](../FermixFormal/Basic.lean)),
  backed by read-only `rfl`/`exact`/`decide` locks in [SpecCheck.lean](../SpecCheck.lean),
  axiom auditing in [AuditAxioms.lean](../AuditAxioms.lean), and bidirectional SSOT gating in
  [scripts/verify_ssot.py](../scripts/verify_ssot.py).
- **Rationale:** Prevents accidental or agent-induced weakening of theorem statements while
  discharging proofs, and enables independent auditing via Comparator and `nanoda`.

## ADR-F03: Formalizing Compiler Gaps as Machine-Checked Counterexample Witnesses

- **Decision:** Whenever the formal metatheory identifies a divergence in `fermix-lang/fermix`'s
  Stage-0 or Stage-1 compiler, record it both as a machine-checked counterexample theorem in
  `FermixFormal/*` and as a tracked work item in [docs/ROADMAP.md](ROADMAP.md) and
  `fermix-lang/fermix` Issues.
- **Rationale:** Turns formal verification from a post-hoc paper exercise into an active
  engineering driver for hardening Fermix's self-hosted compiler.
