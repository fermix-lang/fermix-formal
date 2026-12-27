import Lean

/-!
Automatic full-environment axiom audit for `FermixFormalCore`.

Walks **every** declaration inside every `FermixFormal*` module (not just the manually
maintained list in `AuditAxioms.lean`) and follows all transitive constant dependencies
(`ConstantInfo.type` + `ConstantInfo.value?`) with a shared visited set. Exits non-zero if
any reachable `axiomInfo` is outside `{propext, Quot.sound, Classical.choice}` (including
`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom `axiom`).

Run with:
  lake env lean --run scripts/check_all_env_axioms.lean
-/

open Lean

private def allowedAxioms : Array Name :=
  #[`propext, `Quot.sound, `Classical.choice]

private def isFermixModule (modName : Name) : Bool :=
  let s := modName.toString
  s == "FermixFormalCore" || s.startsWith "FermixFormal."

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `FermixFormalCore }] {}
  let mut checked : Nat := 0
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[]
  let mut badAxioms : Array Name := #[]

  for (modName, modIdx) in env.header.moduleNames.zipIdx do
    if !isFermixModule modName then
      continue
    let modData := env.header.moduleData[modIdx]!
    for constName in modData.constNames do
      checked := checked + 1
      if !visited.contains constName then
        visited := visited.insert constName
        stack := stack.push constName

  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    let some ci := env.find? c | continue
    match ci with
    | .axiomInfo _ =>
        if !allowedAxioms.contains c then
          badAxioms := badAxioms.push c
    | _ =>
        let used := ci.getUsedConstantsAsSet
        for u in used do
          if !visited.contains u then
            visited := visited.insert u
            stack := stack.push u

  if checked == 0 then
    IO.eprintln "ERROR: checked 0 declarations in FermixFormalCore"
    return 1
  if !badAxioms.isEmpty then
    IO.eprintln s!"ERROR: {badAxioms.size} disallowed reachable axiom(s) in FermixFormalCore:"
    for ax in badAxioms do
      IO.eprintln s!"  - {ax}"
    return 1

  IO.println s!"OK: {checked} FermixFormal* declarations ({visited.size} transitive constants) depend only on {allowedAxioms.toList}"
  return 0
