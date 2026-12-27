import Lean
import FermixFormal
import FermixFormalCore
import Solution
import SpecCheck

/-!
Emit explicit declaration roots for `lean4export` + `nanoda_bin` replay.

Uses the exact same `isAuditedModule` / `inAuditedModule` owning-module filter
as `AuditEnv.lean` over `env.constants.map₁`, covering `FermixFormal`,
`FermixFormalCore`, every `FermixFormal.*` module, `Solution`, and `SpecCheck`
(including `_private.<mod>.*` theorems).

Excludes only `ci.isUnsafe` declarations (in a passing `AuditEnv.lean` run,
only compiler-generated `*.ctorIdx._impl` helpers), and fails closed if zero
declarations are emitted.

Run with:
  lake env lean scripts/list_audited_decls.lean
-/

open Lean Elab Command

private def isAuditedModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "FermixFormal" || s == "FermixFormalCore" || s.startsWith "FermixFormal." ||
    s == "Solution" || s == "SpecCheck"

private def inAuditedModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | some modName => isAuditedModule modName
      | none => false
  | none => false

run_cmd do
  let env ← getEnv
  let mut decls : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if inAuditedModule env n && !ci.isUnsafe then
      decls := decls.push n.toString
  if decls.size == 0 then
    throwError "list_audited_decls: matched 0 declarations (empty export root list)"
  for name in decls.qsort (· < ·) do
    IO.println name
