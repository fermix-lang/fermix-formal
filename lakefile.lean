import Lake
open Lake DSL

package «fermix-formal» where
  -- Formal Lean 4 metatheory and memory-safety proofs for the Fermix programming language.

/-- The zero-axiom core library: `FermixFormal/Basic.lean` plus all pillar modules.
The glob pulls in every module under `FermixFormal/`, so a newly added file cannot silently
escape the build. -/
@[default_target]
lean_lib «FermixFormal» where
  globs := #[.andSubmodules `FermixFormal, .one `FermixFormalCore]

/-- The advertised statement surface (Challenge-Solution separation).
Its proofs are `sorry`, so it is deliberately not a default target: `lake build` must stay
warning-clean. -/
lean_lib «Challenge» where
  roots := #[`Challenge]

/-- The real proofs, imported from `FermixFormal.Basic`.
Comparator builds this target by name (`lake build Solution`), so it is a Lake target in its
own right. -/
@[default_target]
lean_lib «Solution» where
  roots := #[`Solution]

/-- The definition / statement / witness lock for all core modules.
Contains only `example`s: verbatim definition locks (`rfl`), exact theorem-type restatements
(`exact`), and concrete anchors (`by decide`).  Compiled in CI with `warningAsError`. -/
lean_lib «SpecCheck» where
  roots := #[`SpecCheck]

/-- Executable Lean 4 translation validator CLI (`fmx-tv`, schema `fmx-tv-v1`).
Kept outside `FermixFormalCore` so `Lean.Data.Json` and `IO` never enter the zero-axiom
kernel library. -/
@[default_target]
lean_exe «fmx-tv» where
  root := `TvCli
