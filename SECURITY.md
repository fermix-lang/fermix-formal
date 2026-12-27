# Security Policy

## Reporting Soundness Bugs or Security Issues

If you discover:
- a soundness flaw in the formal specification (`FermixFormal/*.lean`),
- a bypass of the axiom/SSOT/anti-tamper verification gates, or
- an unpatched memory-safety soundness bug in the Fermix compiler (`fermix-lang/fermix`),

please open a GitHub Security Advisory on `fermix-lang/fermix-formal` (or `fermix-lang/fermix`
for compiler issues) rather than posting exploit material publicly before triage.

## Trusted Computing Base (TCB)

Every core theorem in `fermix-formal` is verified by:
1. Lean 4 kernel (`lake build --wfail`),
2. Layer 1 full-environment hygiene audit (`AuditEnv.lean`, axioms ⊆ `{propext, Quot.sound, Classical.choice}` and zero `unsafe`/`opaque`/`partial`/`@[implemented_by]`/`@[extern]`),
3. Standalone `leanchecker` replay, and
4. Independent Rust kernel replay (`lean4export` + `nanoda_bin`) with strict axiom whitelist.
