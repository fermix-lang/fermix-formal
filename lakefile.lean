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
  moreLeanArgs := #["-DwarningAsError=true"]

/-- The real proofs, imported from `FermixFormal.Basic`. -/
@[default_target]
lean_lib «Solution» where
  roots := #[`Solution]
  moreLeanArgs := #["-DwarningAsError=true"]

/-- The definition / statement / witness lock for all core modules.
Contains only `example`s: verbatim definition locks (`rfl`), exact theorem-type restatements
(`exact`), and concrete anchors (`by decide`).  Compiled in CI with `-DwarningAsError=true`. -/
@[default_target]
lean_lib «SpecCheck» where
  roots := #[`SpecCheck]
  moreLeanArgs := #["-DwarningAsError=true"]

/-- Executable Lean 4 translation validator CLI (`fmx-tv`, schema `fmx-tv-v1`).
Kept outside `FermixFormalCore` so `Lean.Data.Json` and `IO` never enter the zero-axiom
kernel library. -/
@[default_target]
lean_exe «fmx-tv» where
  root := `TvCli
  moreLeanArgs := #["-DwarningAsError=true"]
