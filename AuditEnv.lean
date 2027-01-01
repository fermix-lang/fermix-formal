import Lean
import FermixFormal
import FermixFormalCore
import Solution
import SpecCheck

/-!
Layer 1 in-process Lean 4 environment hygiene audit (`AuditEnv.lean`).

Covers `FermixFormal`, `FermixFormalCore`, every `FermixFormal.*` module,
`Solution`, and `SpecCheck`.
Iterates both `env.constants.map₁` (imported `.olean` constants) and
`env.constants.map₂` (declarations elaborated in this file), filtering by owning
module (`env.getModuleIdxFor?`) rather than name prefix so `_private.<mod>.*`
theorems are never skipped.

Checks per target constant:
1. `Lean.collectAxioms` subset of `{propext, Quot.sound, Classical.choice}`
   (catches `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms).
2. `ci.isUnsafe == true`.
3. `ConstantInfo.opaqueInfo` or `._unsafe_rec` auxiliary for a non-total declaration
   (catches `opaque` and `partial def`, whose `isUnsafe` is `false`).
4. `Lean.Compiler.getImplementedBy?` is `some _`.
5. `Lean.isExtern` or `(Lean.getExternAttrData? env n).isSome`.

Only two compiler-generated Lean v4.36.0 helpers are narrowly exempted (and counted):
- `<Inductive>.ctorIdx` / `<Inductive>.ctorIdx._impl` emitted for every `inductive`.
- `*.instRepr*.repr[_N]` emitted by `deriving Repr` for recursive inductives,
  pinned by an explicit allowlist of the exact constant names currently
  present in audited modules (and still requiring codomain head `Std.Format`).

`TvCli` (`lean_exe «fmx-tv»` in `lakefile.lean`) is intentionally NOT
imported or audited here: it imports `Lean.Data.Json`, uses `IO`, and contains
`partial def` JSON decoders outside the zero-axiom proof kernel boundary.

Asserts `seen > 0` so an empty audit can never silently pass.

NOTE: `AuditEnv.lean` is Layer 1 (in-process Lean hygiene) only; it does NOT
replace Layer 2 out-of-process independent kernel replay (`leanchecker` /
`lean4export` + `nanoda_bin`).

Run with:
  lake env lean -DwarningAsError=true AuditEnv.lean
-/

open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[`propext, `Quot.sound, `Classical.choice]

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

private def isInductName (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo _) => true
  | _ => false

/-- Lean 4.36.0 emits `@[implemented_by T.ctorIdx._impl] def T.ctorIdx` for every inductive. -/
private def isAutoCtorIdx (env : Environment) (n : Name) : Bool :=
  n.getString! == "ctorIdx" && isInductName env n.getPrefix

private def isAutoCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  n.getString! == "_impl" && isAutoCtorIdx env n.getPrefix

private def codomainHeadName : Expr → Option Name
  | .forallE _ _ body _ => codomainHeadName body
  | .mdata _ e => codomainHeadName e
  | e => e.getAppFn.constName?

/-- Explicit pinned allowlist of Lean 4.36.0 `deriving Repr` opaque helpers
    currently emitted in the audited proof modules. Wildcard `instRepr*.repr*`
    matching is intentionally forbidden so forged names such as
    `opaque instReprEvil.repr : Unit → Std.Format` are rejected. -/
private def allowedAutoReprOpaques : Array Name := #[
  `FermixFormal.AbiClassifier.instReprStructuralLayout.repr,
  `FermixFormal.CoreIrLowering.instReprSurfBranchExpr.repr_1,
  `FermixFormal.CoreIrLowering.instReprSurfBranchExpr.repr_2,
  `FermixFormal.CoreIrLowering.instReprSurfMatchArms.repr_1,
  `FermixFormal.CoreIrLowering.instReprSurfMatchArms.repr_2,
  `FermixFormal.FCoreV2ControlExprAndCast.instReprCtrlArms.repr_1,
  `FermixFormal.FCoreV2ControlExprAndCast.instReprCtrlArms.repr_2,
  `FermixFormal.FCoreV2ControlExprAndCast.instReprCtrlExpr.repr_1,
  `FermixFormal.FCoreV2ControlExprAndCast.instReprCtrlExpr.repr_2,
  `FermixFormal.VerifiedLowering.instReprMatchArms.repr_1,
  `FermixFormal.VerifiedLowering.instReprMatchArms.repr_2,
  `FermixFormal.VerifiedLowering.instReprMatchSurfStmt.repr_1,
  `FermixFormal.VerifiedLowering.instReprMatchSurfStmt.repr_2,
  `FermixFormal.instReprTy.repr
]

private def isAutoReprOpaque (env : Environment) (n : Name) : Bool :=
  let isAllowed := allowedAutoReprOpaques.contains n
  let hasFormatCodomain :=
    match env.find? n with
    | some ci => codomainHeadName ci.type == some ``Std.Format
    | none => false
  isAllowed && hasFormatCodomain

private def isNonTotalUnsafeRec (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_unsafe_rec" =>
      match env.find? p with
      | some (.defnInfo d) => d.safety == .unsafe
      | some (.opaqueInfo _) => true
      | _ => true
  | _ => false

private def checkOne (env : Environment) (n : Name) (ci : ConstantInfo) :
    CommandElabM (Array String × Bool) := do
  let mut vs : Array String := #[]
  let mut exempted := false
  if ci.isUnsafe then
    if isAutoCtorIdxImpl env n then
      exempted := true
    else
      vs := vs.push s!"{n}: unsafe declaration"
  match ci with
  | .opaqueInfo _ =>
      if isAutoReprOpaque env n then
        exempted := true
      else
        vs := vs.push s!"{n}: opaque/partial declaration"
  | _ => pure ()
  if isNonTotalUnsafeRec env n then
    if isAutoReprOpaque env n.getPrefix then
      exempted := true
    else
      vs := vs.push s!"{n}: partial/unsafe recursion helper (._unsafe_rec)"
  if let some target := Compiler.getImplementedBy? env n then
    if isAutoCtorIdx env n && target == n.str "_impl" then
      exempted := true
    else
      vs := vs.push s!"{n}: @[implemented_by {target}] override"
  if isExtern env n || (getExternAttrData? env n).isSome then
    vs := vs.push s!"{n}: @[extern] binding"
  let axs ← collectAxioms n
  let extra := axs.filter (fun ax => !allowedAxioms.contains ax)
  if !extra.isEmpty then
    vs := vs.push s!"{n}: disallowed axioms {extra.toList}"
  return (vs, exempted)

run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  let mut seenMap1 : Nat := 0
  let mut seenMap2 : Nat := 0
  let mut seenPrivate : Nat := 0
  let mut seenExempt : Nat := 0
  let mut violations : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if inAuditedModule env n then
      seen := seen + 1
      seenMap1 := seenMap1 + 1
      if n.toString.startsWith "_private." then
        seenPrivate := seenPrivate + 1
      let (vs, ex) ← checkOne env n ci
      if ex then seenExempt := seenExempt + 1
      violations := violations ++ vs
  for (n, ci) in env.constants.map₂.toList do
    seen := seen + 1
    seenMap2 := seenMap2 + 1
    if n.toString.startsWith "_private." then
      seenPrivate := seenPrivate + 1
    let (vs, ex) ← checkOne env n ci
    if ex then seenExempt := seenExempt + 1
    violations := violations ++ vs
  if seen == 0 then
    throwError "AuditEnv: scanned 0 declarations (empty audit)"
  if !violations.isEmpty then
    throwError m!"AuditEnv: {violations.size} violation(s) detected:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AuditEnv: OK ({seen} declarations checked: map₁={seenMap1}, map₂={seenMap2}, private={seenPrivate}, compiler-exempt={seenExempt}; axioms ⊆ {allowedAxioms.toList})"
