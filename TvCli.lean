import Lean.Data.Json
import FermixFormal.TranslationValidator
import FermixFormal.CfgDataflow
import FermixFormal.CoreIrLowering
import FermixFormal.C23Refinement
import FermixFormal.FlattenAudit
import FermixFormal.BorrowSlice
import FermixFormal.SourceCrossCheck
import FermixFormal.AbiClassifier

/-!
# `fmx-tv` — Executable Lean 4 Translation Validator CLI (`fmx-tv-v1` & `fmx-tv-v2`)

Standalone executable wrapper around `FermixFormal.TranslationValidator`:
- `fmx-tv-v1`: `validateWitness` (`defer` / `errdefer` / `@builtin` / `sinkReinit`)
- `fmx-tv-v2` (`kind: "drop"`): `validateDropWitness` (automatic `_fmx_drop_<x>` drop-flag lowering)
- `fmx-tv-v2` (`kind: "bce"`): `validateBceWitness` (interval-guarded bounds-check elimination)
- `fmx-tv-v2` (`kind: "cursor-bce"`): `validateCursorBceWitness` (dynamic cursor-guard BCE & fixed-width LE/wildcopy intrinsics)

Kept outside `FermixFormalCore` so `Lean.Data.Json` and `IO` never enter the zero-axiom
kernel library.

Usage:
  lake exe fmx-tv --self-test
  lake exe fmx-tv --check <witness.json>
  lake exe fmx-tv --help
-/

namespace FermixFormal.TvCli

open Lean (Json)
open FermixFormal.VerifiedLowering
open FermixFormal.VerifiedDropBceLowering
open FermixFormal.TranslationValidator
open FermixFormal.CfgDataflow
open FermixFormal.CoreIrLowering
open FermixFormal.C23Refinement
open FermixFormal.FlattenAudit

/-- Schema identifiers enforced by `fmx-tv --check`. -/
def schemaVersion : String := "fmx-tv-v1"
def schemaVersionV2 : String := "fmx-tv-v2"
def schemaVersionV3 : String := "fmx-tv-v3"

/-! ## 1. JSON Decoding Helpers -/

private def getField (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key

private def getStrField (j : Json) (key : String) : Except String String := do
  let v ← getField j key
  v.getStr?

private def getIntField (j : Json) (key : String) : Except String Int := do
  let v ← getField j key
  v.getInt?

private def getNatField (j : Json) (key : String) : Except String Nat := do
  let v ← getField j key
  v.getNat?

private def getBoolField (j : Json) (key : String) : Except String Bool := do
  let v ← getField j key
  v.getBool?

/-! ## 2. JSON Decoding (`fmx-tv-v1`: `SurfStmt` / `CoreStmt`) -/

partial def decodeSurfStmt (j : Json) : Except String SurfStmt := do
  let op ← getStrField j "op"
  match op with
  | "skip" => pure .skip
  | "builtinPrint" =>
      pure (.builtinPrint (← getIntField j "val"))
  | "builtinAssert" =>
      pure (.builtinAssert (← getBoolField j "cond"))
  | "builtinPanic" =>
      pure (.builtinPanic (← getIntField j "code"))
  | "call" =>
      pure (.call (← getNatField j "fnId"))
  | "assign" =>
      pure (.assign (← getNatField j "varId") (← getIntField j "val"))
  | "sinkReinit" =>
      pure (.sinkReinit (← getNatField j "varId") (← getIntField j "val"))
  | "seq" =>
      let s1 ← decodeSurfStmt (← getField j "s1")
      let s2 ← decodeSurfStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "block" =>
      let body ← decodeSurfStmt (← getField j "body")
      pure (.block body)
  | "ifThenElse" =>
      let cond ← getBoolField j "cond"
      let tBranch ← decodeSurfStmt (← getField j "tBranch")
      let fBranch ← decodeSurfStmt (← getField j "fBranch")
      pure (.ifThenElse cond tBranch fBranch)
  | "retOk" =>
      pure (.retOk (← getIntField j "val"))
  | "retErr" =>
      pure (.retErr (← getIntField j "errCode"))
  | "defer" =>
      let body ← decodeSurfStmt (← getField j "body")
      pure (.defer body)
  | "errdefer" =>
      let body ← decodeSurfStmt (← getField j "body")
      pure (.errdefer body)
  | other =>
      throw s!"unknown SurfStmt op: '{other}'"

partial def decodeCoreStmt (j : Json) : Except String CoreStmt := do
  let op ← getStrField j "op"
  match op with
  | "skip" => pure .skip
  | "builtinPrint" =>
      pure (.builtinPrint (← getIntField j "val"))
  | "builtinAssert" =>
      pure (.builtinAssert (← getBoolField j "cond"))
  | "builtinPanic" =>
      pure (.builtinPanic (← getIntField j "code"))
  | "call" =>
      pure (.call (← getNatField j "fnId"))
  | "assign" =>
      pure (.assign (← getNatField j "varId") (← getIntField j "val"))
  | "sinkReinit" =>
      pure (.sinkReinit (← getNatField j "varId") (← getIntField j "val"))
  | "seq" =>
      let s1 ← decodeCoreStmt (← getField j "s1")
      let s2 ← decodeCoreStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "ifThenElse" =>
      let cond ← getBoolField j "cond"
      let tBranch ← decodeCoreStmt (← getField j "tBranch")
      let fBranch ← decodeCoreStmt (← getField j "fBranch")
      pure (.ifThenElse cond tBranch fBranch)
  | "retOk" =>
      pure (.retOk (← getIntField j "val"))
  | "retErr" =>
      pure (.retErr (← getIntField j "errCode"))
  | "defer" | "errdefer" | "block" =>
      throw s!"disallowed surface-only op '{op}' in lowered CoreStmt (CoreStmt must be defer-free)"
  | other =>
      throw s!"unknown CoreStmt op: '{other}'"

/-! ## 3. JSON Decoding (`fmx-tv-v2`: `DropSurfStmt`/`DropCoreStmt` & `BceSurfStmt`/`BceCoreStmt`) -/

partial def decodeDropSurfStmt (j : Json) : Except String DropSurfStmt := do
  let op ← getStrField j "op"
  match op with
  | "nop" | "skip" => pure .skip
  | "varDecl" =>
      pure (.varDecl (← getNatField j "varId"))
  | "sinkMove" =>
      pure (.sinkMove (← getNatField j "varId"))
  | "overwrite" =>
      pure (.overwrite (← getNatField j "varId"))
  | "seq" =>
      let s1 ← decodeDropSurfStmt (← getField j "s1")
      let s2 ← decodeDropSurfStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "branch" =>
      let cond ← getBoolField j "cond"
      let t ← decodeDropSurfStmt (← getField j "t")
      let e ← decodeDropSurfStmt (← getField j "e")
      pure (.branch cond t e)
  | "flagSet" | "flagClear" | "ifFlagDrop" =>
      throw s!"disallowed core-only op '{op}' in surface DropSurfStmt"
  | other =>
      throw s!"unknown DropSurfStmt op: '{other}'"

partial def decodeDropCoreStmt (j : Json) : Except String DropCoreStmt := do
  let op ← getStrField j "op"
  match op with
  | "nop" | "skip" => pure .skip
  | "flagSet" =>
      pure (.flagSet (← getNatField j "varId"))
  | "flagClear" =>
      pure (.flagClear (← getNatField j "varId"))
  | "ifFlagDrop" =>
      pure (.ifFlagDrop (← getNatField j "varId"))
  | "seq" =>
      let s1 ← decodeDropCoreStmt (← getField j "s1")
      let s2 ← decodeDropCoreStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "branch" =>
      let cond ← getBoolField j "cond"
      let t ← decodeDropCoreStmt (← getField j "t")
      let e ← decodeDropCoreStmt (← getField j "e")
      pure (.branch cond t e)
  | "varDecl" | "sinkMove" | "overwrite" =>
      throw s!"disallowed surface-only op '{op}' in lowered DropCoreStmt"
  | other =>
      throw s!"unknown DropCoreStmt op: '{other}'"

partial def decodeBceSurfStmt (j : Json) : Except String BceSurfStmt := do
  let op ← getStrField j "op"
  match op with
  | "nop" | "skip" => pure .skip
  | "checkedIdx" =>
      pure (.checkedIdx (← getNatField j "idx") (← getNatField j "len"))
  | "checkedLoop" =>
      pure (.checkedLoop (← getNatField j "bound") (← getNatField j "len"))
  | "guardedLoop" =>
      let bound ← getNatField j "bound"
      let len ← getNatField j "len"
      pure (.ifBoundLeLen bound len (.checkedLoop bound len))
  | "ifBoundLeLen" =>
      let bound ← getNatField j "bound"
      let len ← getNatField j "len"
      let body ← decodeBceSurfStmt (← getField j "body")
      pure (.ifBoundLeLen bound len body)
  | "seq" =>
      let s1 ← decodeBceSurfStmt (← getField j "s1")
      let s2 ← decodeBceSurfStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "uncheckedIdx" | "uncheckedLoop" | "guardedUncheckedLoop" =>
      throw s!"disallowed core-only op '{op}' in surface BceSurfStmt"
  | other =>
      throw s!"unknown BceSurfStmt op: '{other}'"

partial def decodeBceCoreStmt (j : Json) : Except String BceCoreStmt := do
  let op ← getStrField j "op"
  match op with
  | "nop" | "skip" => pure .skip
  | "checkedIdx" =>
      pure (.checkedIdx (← getNatField j "idx") (← getNatField j "len"))
  | "uncheckedIdx" =>
      pure (.uncheckedIdx (← getNatField j "idx"))
  | "checkedLoop" =>
      pure (.checkedLoop (← getNatField j "bound") (← getNatField j "len"))
  | "uncheckedLoop" =>
      pure (.uncheckedLoop (← getNatField j "bound"))
  | "guardedUncheckedLoop" =>
      let bound ← getNatField j "bound"
      let len ← getNatField j "len"
      pure (.ifBoundLeLen bound len (.uncheckedLoop bound))
  | "ifBoundLeLen" =>
      let bound ← getNatField j "bound"
      let len ← getNatField j "len"
      let body ← decodeBceCoreStmt (← getField j "body")
      pure (.ifBoundLeLen bound len body)
  | "seq" =>
      let s1 ← decodeBceCoreStmt (← getField j "s1")
      let s2 ← decodeBceCoreStmt (← getField j "s2")
      pure (.seq s1 s2)
  | "guardedLoop" =>
      throw s!"disallowed surface-only op '{op}' in lowered BceCoreStmt"
  | other =>
      throw s!"unknown BceCoreStmt op: '{other}'"

def decodeCursorAccessOp (s : String) : Except String CursorAccessOp :=
  match s with
  | "idx" => pure .idx
  | "load_u16_le" => pure .loadU16Le
  | "load_u32_le" => pure .loadU32Le
  | "load_u64_le" => pure .loadU64Le
  | "copy_8" => pure .copy8
  | "copy_16" => pure .copy16
  | other => throw s!"unknown cursor-bce op: '{other}'"

def encodeCursorAccessOp : CursorAccessOp → String
  | .idx => "idx"
  | .loadU16Le => "load_u16_le"
  | .loadU32Le => "load_u32_le"
  | .loadU64Le => "load_u64_le"
  | .copy8 => "copy_8"
  | .copy16 => "copy_16"

def decodeCursorGuardSpec (j : Json) : Except String CursorGuardSpec := do
  let pos ← getNatField j "pos"
  let margin ← getNatField j "margin"
  let len ← getNatField j "len"
  pure { pos, margin, len }

def decodeCursorAccessSpec (j : Json) : Except String CursorAccessSpec := do
  let opStr ← getStrField j "op"
  let op ← decodeCursorAccessOp opStr
  let offset ← getNatField j "offset"
  let width ← getNatField j "width"
  let elided ← getBoolField j "elided"
  pure { op, offset, width, elided }

def decodeCursorAccessList (j : Json) : Except String (List CursorAccessSpec) := do
  let arr ← j.getArr?
  let mut out : List CursorAccessSpec := []
  for item in arr do
    let spec ← decodeCursorAccessSpec item
    out := out ++ [spec]
  pure out


/-! ## 3b. JSON Decoding (`fmx-tv-v3`: `kind: "cfg"` & `kind: "core-ir"`) -/

private def decodeNatArray (j : Json) : Except String (List Nat) := do
  let arr ← j.getArr?
  let mut out : List Nat := []
  for item in arr do
    out := out ++ [← item.getNat?]
  pure out

private def decodeStrArray (j : Json) : Except String (List String) := do
  let arr ← j.getArr?
  let mut out : List String := []
  for item in arr do
    out := out ++ [← item.getStr?]
  pure out

private def decodeMoveLatArray (j : Json) : Except String (List MoveLat) := do
  let arr ← j.getArr?
  let mut out : List MoveLat := []
  for item in arr do
    let n ← item.getNat?
    match MoveLat.ofNat? n with
    | some v => out := out ++ [v]
    | none => throw s!"invalid MoveLat code {n} (expected 0..3)"
  pure out

private def decodeInitLatArray (j : Json) : Except String (List InitLat) := do
  let arr ← j.getArr?
  let mut out : List InitLat := []
  for item in arr do
    let n ← item.getNat?
    match InitLat.ofNat? n with
    | some v => out := out ++ [v]
    | none => throw s!"invalid InitLat code {n} (expected 0..3)"
  pure out

def decodeCfgSymbol (j : Json) : Except String CfgSymbol := do
  let id ← getNatField j "id"
  let name ← getStrField j "name"
  let isDrop ← getBoolField j "isDrop"
  let isUninitBuf ← getBoolField j "isUninitBuf"
  let bufLen ← getNatField j "bufLen"
  pure { id, name, isDrop, isUninitBuf, bufLen }

def decodeCfgOp (j : Json) : Except String CfgOp := do
  let op ← getStrField j "op"
  let sym ← getNatField j "sym"
  match op with
  | "decl" => pure (.decl sym)
  | "move" => pure (.move sym)
  | "assign" => pure (.assign sym)
  | "use" => pure (.use sym)
  | "buf_fill" => pure (.bufFill sym)
  | "buf_read" => pure (.bufRead sym)
  | other => throw s!"unknown fmx-tv-v3 cfg op: '{other}'"

def decodeCfgBlock (j : Json) : Except String CfgBlock := do
  let id ← getNatField j "id"
  let reachable ← getBoolField j "reachable"
  let terminator ← getStrField j "terminator"
  let succs ← decodeNatArray (← getField j "succs")
  let moveIn ← decodeMoveLatArray (← getField j "moveIn")
  let moveOut ← decodeMoveLatArray (← getField j "moveOut")
  let initIn ← decodeInitLatArray (← getField j "initIn")
  let initOut ← decodeInitLatArray (← getField j "initOut")
  let opsArr ← (← getField j "ops").getArr?
  let mut ops : List CfgOp := []
  for item in opsArr do
    ops := ops ++ [← decodeCfgOp item]
  pure { id, reachable, terminator, succs, moveIn, moveOut, initIn, initOut, ops }

def decodeCfgFunction (j : Json) : Except String CfgFunction := do
  let name ← getStrField j "name"
  let entry ← getNatField j "entry"
  let symsArr ← (← getField j "symbols").getArr?
  let mut symbols : List CfgSymbol := []
  for item in symsArr do
    symbols := symbols ++ [← decodeCfgSymbol item]
  let blksArr ← (← getField j "blocks").getArr?
  let mut blocks : List CfgBlock := []
  for item in blksArr do
    blocks := blocks ++ [← decodeCfgBlock item]
  pure { name, entry, symbols, blocks }

def decodeCfgWitness (root : Json) : Except String CfgWitness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List CfgFunction := []
  for item in fnsArr do
    functions := functions ++ [← decodeCfgFunction item]
  pure { source, functions }

def decodeCoreIrStep (j : Json) : Except String CoreIrStep := do
  let pass ← getStrField j "pass"
  match pass with
  | "match_enum" =>
      let enumName ← getStrField j "enumName"
      let variantCount ← getNatField j "variantCount"
      let coveredVariants ← getNatField j "coveredVariants"
      let hasWildcard ← getBoolField j "hasWildcard"
      let exhaustive ← getBoolField j "exhaustive"
      pure (.matchEnum enumName variantCount coveredVariants hasWildcard exhaustive)
  | "try_catch" =>
      let fallibleCalls ← getNatField j "fallibleCalls"
      let catchHandlers ← getNatField j "catchHandlers"
      let errPropagations ← getNatField j "errPropagations"
      let errDefersRunBeforeReturn ← getBoolField j "errDefersRunBeforeReturn"
      pure (.tryCatch fallibleCalls catchHandlers errPropagations errDefersRunBeforeReturn)
  | "closure_env" =>
      let closureName ← getStrField j "closureName"
      let capturedSyms ← decodeStrArray (← getField j "capturedSyms")
      let escaping ← getBoolField j "escaping"
      let envStructFields ← getNatField j "envStructFields"
      pure (.closureEnv closureName capturedSyms escaping envStructFields)
  | "monomorph" =>
      let templateName ← getStrField j "templateName"
      let typeArgs ← decodeStrArray (← getField j "typeArgs")
      let instanceName ← getStrField j "instanceName"
      let topoOrderIndex ← getNatField j "topoOrderIndex"
      pure (.monomorph templateName typeArgs instanceName topoOrderIndex)
  | "anf_seq" =>
      let evalOrder ← getStrField j "evalOrder"
      let bindingCount ← getNatField j "bindingCount"
      pure (.anfSeq evalOrder bindingCount)
  | other =>
      throw s!"unknown fmx-tv-v3 core-ir pass: '{other}'"

def decodeCoreIrFunction (j : Json) : Except String CoreIrFunction := do
  let name ← getStrField j "name"
  let isGenericInstance ← getBoolField j "isGenericInstance"
  let mangledName ← getStrField j "mangledName"
  let stepsArr ← (← getField j "loweringSteps").getArr?
  let mut loweringSteps : List CoreIrStep := []
  for item in stepsArr do
    loweringSteps := loweringSteps ++ [← decodeCoreIrStep item]
  let surfaceOpCount ← getNatField j "surfaceOpCount"
  let coreOpCount ← getNatField j "coreOpCount"
  pure { name, isGenericInstance, mangledName, loweringSteps, surfaceOpCount, coreOpCount }

def decodeCoreIrWitness (root : Json) : Except String CoreIrWitness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List CoreIrFunction := []
  for item in fnsArr do
    functions := functions ++ [← decodeCoreIrFunction item]
  pure { source, functions }

def decodeStackFrameSpec (j : Json) : Except String StackFrameSpec := do
  let slot ← getStrField j "slot"
  let sizeBytes ← getNatField j "sizeBytes"
  let alignBytes ← getNatField j "alignBytes"
  let initBeforeRead ← getBoolField j "initBeforeRead"
  let escapesFrame ← getBoolField j "escapesFrame"
  pure { slot, sizeBytes, alignBytes, initBeforeRead, escapesFrame }

def decodeC23Op (j : Json) : Except String C23Op := do
  let kind ← getStrField j "kind"
  match kind with
  | "arith_wrapv" =>
      let coreOp ← getStrField j "coreOp"
      let c23Expr ← getStrField j "c23Expr"
      let signedWrapDefined ← getBoolField j "signedWrapDefined"
      pure (.arithWrapv coreOp c23Expr signedWrapDefined)
  | "memcpy_fixed" =>
      let widthBytes ← getNatField j "widthBytes"
      let alignedRequired ← getBoolField j "alignedRequired"
      let boundsGuarded ← getBoolField j "boundsGuarded"
      let nonOverlapping ← getBoolField j "nonOverlapping"
      pure (.memcpyFixed widthBytes alignedRequired boundsGuarded nonOverlapping)
  | "bounds_access" =>
      let checkedOrElided ← getBoolField j "checkedOrElided"
      let oobTraps ← getBoolField j "oobTraps"
      pure (.boundsAccess checkedOrElided oobTraps)
  | "stack_read" =>
      let slot ← getStrField j "slot"
      let initialized ← getBoolField j "initialized"
      pure (.stackRead slot initialized)
  | other =>
      throw s!"unknown fmx-tv-v3 c23-refinement op kind: '{other}'"

def decodeC23Function (j : Json) : Except String C23Function := do
  let name ← getStrField j "name"
  let wrapvEnabled ← getBoolField j "wrapvEnabled"
  let framesArr ← (← getField j "stackFrames").getArr?
  let mut stackFrames : List StackFrameSpec := []
  for item in framesArr do
    stackFrames := stackFrames ++ [← decodeStackFrameSpec item]
  let opsArr ← (← getField j "ops").getArr?
  let mut ops : List C23Op := []
  for item in opsArr do
    ops := ops ++ [← decodeC23Op item]
  let rawUnalignedDerefCount ← getNatField j "rawUnalignedDerefCount"
  let signedOverflowUbCount ← getNatField j "signedOverflowUbCount"
  let uninitReadCount ← getNatField j "uninitReadCount"
  let danglingEscapeCount ← getNatField j "danglingEscapeCount"
  pure {
    name, wrapvEnabled, stackFrames, ops,
    rawUnalignedDerefCount, signedOverflowUbCount, uninitReadCount, danglingEscapeCount
  }

def decodeC23Witness (root : Json) : Except String C23Witness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let compilerFlags ← decodeStrArray (← getField root "compilerFlags")
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List C23Function := []
  for item in fnsArr do
    functions := functions ++ [← decodeC23Function item]
  pure { source, compilerFlags, functions }

def decodeEscapeState (s : String) : Except String EscapeState :=
  match EscapeState.ofString? s with
  | some st => pure st
  | none =>
      throw s!"invalid flatten-audit escape state: '{s}' (expected 'NoEscape', 'ArgEscape', or 'GlobalEscape')"

def decodeFlattenSymbol (j : Json) : Except String FlattenSymbol := do
  let name ← getStrField j "name"
  let escStr ← getStrField j "escape"
  let escape ← decodeEscapeState escStr
  pure { name, escape }

def decodeFlattenFn (j : Json) : Except String FlattenFn := do
  let name ← getStrField j "name"
  let flattenAnnotated ← getBoolField j "flattenAnnotated"
  let escMaxStr ← getStrField j "escapeMax"
  let escapeMax ← decodeEscapeState escMaxStr
  let aliasingDisjoint ← getBoolField j "aliasingDisjoint"
  let indirectCallCount ← getNatField j "indirectCallCount"
  let topIntervalCount ← getNatField j "topIntervalCount"
  let residualAssertCount ← getNatField j "residualAssertCount"
  let effectMask ← getNatField j "effectMask"
  let symsArr ← (← getField j "symbols").getArr?
  let mut symbols : List FlattenSymbol := []
  for item in symsArr do
    symbols := symbols ++ [← decodeFlattenSymbol item]
  pure {
    name, flattenAnnotated, escapeMax, aliasingDisjoint,
    indirectCallCount, topIntervalCount, residualAssertCount, effectMask, symbols
  }

def decodeFlattenWitness (root : Json) : Except String FlattenWitness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List FlattenFn := []
  for item in fnsArr do
    functions := functions ++ [← decodeFlattenFn item]
  pure { source, functions }


def decodeBorrowParamMode (s : String) : Except String FermixFormal.BorrowSlice.ParamMode :=
  match FermixFormal.BorrowSlice.ParamMode.ofString? s with
  | some m => pure m
  | none =>
      throw s!"invalid borrow-slice param mode: '{s}' (expected 'byVal', 'in', or 'inout')"

def decodeBorrowSliceKind (s : String) : Except String FermixFormal.BorrowSlice.SliceKind :=
  match FermixFormal.BorrowSlice.SliceKind.ofString? s with
  | some k => pure k
  | none =>
      throw s!"invalid borrow-slice slice kind: '{s}' (expected 'readSlice' or 'mutSlice')"

def decodeBorrowAccessKind (s : String) : Except String FermixFormal.BorrowSlice.AccessKind :=
  match FermixFormal.BorrowSlice.AccessKind.ofString? s with
  | some k => pure k
  | none =>
      throw s!"invalid borrow-slice access mode: '{s}' (expected 'byVal', 'in', 'inout', 'readSlice', or 'mutSlice')"

def decodeBorrowParamSpec (j : Json) : Except String FermixFormal.BorrowSlice.BorrowParamSpec := do
  let name ← getStrField j "name"
  let mode ← decodeBorrowParamMode (← getStrField j "mode")
  let sizeBytes ← getNatField j "sizeBytes"
  let mutated ← getBoolField j "mutated"
  pure { name, mode, sizeBytes, mutated }

def decodeBorrowAccess (j : Json) : Except String FermixFormal.BorrowSlice.Access := do
  let root ← getNatField j "root"
  let kind ← decodeBorrowAccessKind (← getStrField j "mode")
  pure { root, kind }

def decodeBorrowCallSiteSpec (j : Json) : Except String FermixFormal.BorrowSlice.BorrowCallSiteSpec := do
  let callee ← getStrField j "callee"
  let argsArr ← (← getField j "args").getArr?
  let mut args : List FermixFormal.BorrowSlice.Access := []
  for item in argsArr do
    args := args ++ [← decodeBorrowAccess item]
  pure { callee, args }

def decodeBorrowSliceViewSpec (j : Json) : Except String FermixFormal.BorrowSlice.BorrowSliceViewSpec := do
  let name ← getStrField j "name"
  let root ← getNatField j "root"
  let kind ← decodeBorrowSliceKind (← getStrField j "kind")
  let escapesScope ← getBoolField j "escapesScope"
  pure { name, root, kind, escapesScope }

def decodeBorrowSliceFn (j : Json) : Except String FermixFormal.BorrowSlice.BorrowSliceFn := do
  let name ← getStrField j "name"
  let flattenAnnotated ← getBoolField j "flattenAnnotated"
  let paramsArr ← (← getField j "params").getArr?
  let mut params : List FermixFormal.BorrowSlice.BorrowParamSpec := []
  for item in paramsArr do
    params := params ++ [← decodeBorrowParamSpec item]
  let sitesArr ← (← getField j "callSites").getArr?
  let mut callSites : List FermixFormal.BorrowSlice.BorrowCallSiteSpec := []
  for item in sitesArr do
    callSites := callSites ++ [← decodeBorrowCallSiteSpec item]
  let slicesArr ← (← getField j "slices").getArr?
  let mut slices : List FermixFormal.BorrowSlice.BorrowSliceViewSpec := []
  for item in slicesArr do
    slices := slices ++ [← decodeBorrowSliceViewSpec item]
  pure { name, flattenAnnotated, params, callSites, slices }

def decodeBorrowSliceWitness (root : Json) : Except String FermixFormal.BorrowSlice.BorrowSliceWitness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List FermixFormal.BorrowSlice.BorrowSliceFn := []
  for item in fnsArr do
    functions := functions ++ [← decodeBorrowSliceFn item]
  pure { source, functions }

def decodeCrossCheckFnSpec (j : Json) : Except String FermixFormal.SourceCrossCheck.WitnessFnSpec := do
  let name ← getStrField j "name"
  let flattenAnnotated :=
    match j.getObjVal? "flattenAnnotated" with
    | .ok v => (v.getBool?).toOption.getD false
    | .error _ => false
  let paramModes ←
    match j.getObjVal? "params" with
    | .error _ => pure none
    | .ok pv =>
        let arr ← pv.getArr?
        let mut modes : List FermixFormal.BorrowSlice.ParamMode := []
        for item in arr do
          let modeStr ←
            match item.getStr? with
            | .ok ms => pure ms
            | .error _ => getStrField item "mode"
          let m ← decodeBorrowParamMode modeStr
          modes := modes ++ [m]
        pure (some modes)
  let expectedGuardCount :=
    match j.getObjVal? "guardCount" with
    | .ok v => (v.getNat?).toOption
    | .error _ => none
  let expectedDeferCount :=
    match j.getObjVal? "deferCount" with
    | .ok v => (v.getNat?).toOption
    | .error _ => none
  let expectedReturnCount :=
    match j.getObjVal? "returnCount" with
    | .ok v => (v.getNat?).toOption
    | .error _ => none
  let topIntervalCount :=
    match j.getObjVal? "topIntervalCount" with
    | .ok v => (v.getNat?).toOption
    | .error _ => none
  pure { name, flattenAnnotated, paramModes, expectedGuardCount, expectedDeferCount, expectedReturnCount, topIntervalCount }

def decodeCrossCheckWitness (root : Json) : Except String FermixFormal.SourceCrossCheck.CrossCheckWitness := do
  let source :=
    match root.getObjVal? "source" with
    | .ok v => (v.getStr?).toOption.getD "<unknown>"
    | .error _ => "<unknown>"
  let allowedCallees ←
    match root.getObjVal? "allowedCallees" with
    | .error _ => pure []
    | .ok av =>
        let arr ← av.getArr?
        let mut out : List String := []
        for item in arr do
          out := out ++ [← item.getStr?]
        pure out
  let fnsArr ← (← getField root "functions").getArr?
  let mut functions : List FermixFormal.SourceCrossCheck.WitnessFnSpec := []
  for item in fnsArr do
    functions := functions ++ [← decodeCrossCheckFnSpec item]
  pure { source, functions, allowedCallees }

inductive WitnessFile where
  | v1 (name : String) (surface : SurfStmt) (lowered : CoreStmt)
  | v2Drop (name : String) (surface : DropSurfStmt) (lowered : DropCoreStmt)
  | v2Bce (name : String) (surface : BceSurfStmt) (lowered : BceCoreStmt)
  | v2CursorBce (name : String) (guard : CursorGuardSpec) (accesses : List CursorAccessSpec)
  | v3Cfg (witness : CfgWitness)
  | v3CoreIr (witness : CoreIrWitness)
  | v3C23 (witness : C23Witness)
  | v3FlattenAudit (witness : FlattenWitness)
  | v3BorrowSlice (witness : FermixFormal.BorrowSlice.BorrowSliceWitness)
  | v3SourceCrossCheck (witness : FermixFormal.SourceCrossCheck.CrossCheckWitness)

def decodeWitness (text : String) : Except String WitnessFile := do
  let root ← Json.parse text
  let schema ← getStrField root "schema"
  let name :=
    match root.getObjVal? "name" with
    | .ok v => (v.getStr?).toOption.getD "<unnamed>"
    | .error _ => "<unnamed>"
  if schema == schemaVersion then
    let surfJson ← getField root "surface"
    let coreJson ← getField root "lowered"
    let surface ← decodeSurfStmt surfJson
    let lowered ← decodeCoreStmt coreJson
    pure (.v1 name surface lowered)
  else if schema == schemaVersionV2 then
    let kind ← getStrField root "kind"
    match kind with
    | "drop" =>
        let surfJson ← getField root "surface"
        let coreJson ← getField root "lowered"
        let surface ← decodeDropSurfStmt surfJson
        let lowered ← decodeDropCoreStmt coreJson
        pure (.v2Drop name surface lowered)
    | "bce" =>
        let surfJson ← getField root "surface"
        let coreJson ← getField root "lowered"
        let surface ← decodeBceSurfStmt surfJson
        let lowered ← decodeBceCoreStmt coreJson
        pure (.v2Bce name surface lowered)
    | "cursor-bce" =>
        let guard ← decodeCursorGuardSpec (← getField root "guard")
        let accesses ← decodeCursorAccessList (← getField root "accesses")
        pure (.v2CursorBce name guard accesses)
    | other =>
        throw s!"unsupported fmx-tv-v2 kind '{other}' (expected 'drop', 'bce', or 'cursor-bce')"
  else if schema == schemaVersionV3 then
    let kind ← getStrField root "kind"
    match kind with
    | "cfg" =>
        let w ← decodeCfgWitness root
        pure (.v3Cfg w)
    | "core-ir" =>
        let w ← decodeCoreIrWitness root
        pure (.v3CoreIr w)
    | "c23-refinement" =>
        let w ← decodeC23Witness root
        pure (.v3C23 w)
    | "flatten-audit" =>
        let w ← decodeFlattenWitness root
        pure (.v3FlattenAudit w)
    | "borrow-slice" =>
        let w ← decodeBorrowSliceWitness root
        pure (.v3BorrowSlice w)
    | "source-cross-check" =>
        let w ← decodeCrossCheckWitness root
        pure (.v3SourceCrossCheck w)
    | other =>
        throw s!"unsupported fmx-tv-v3 kind '{other}' (expected 'cfg', 'core-ir', 'c23-refinement', 'flatten-audit', or 'borrow-slice')"
  else
    throw s!"unsupported schema '{schema}' (expected '{schemaVersion}', '{schemaVersionV2}', or '{schemaVersionV3}')"

/-! ## 4. JSON Encoding for Outcomes, Traces, and Verdicts -/

def encodeOutcome : Outcome → Json
  | .normal => Json.mkObj [("kind", Json.str "normal")]
  | .retOk v => Json.mkObj [("kind", Json.str "retOk"), ("val", Json.num v)]
  | .retErr e => Json.mkObj [("kind", Json.str "retErr"), ("errCode", Json.num e)]
  | .panicked c => Json.mkObj [("kind", Json.str "panicked"), ("code", Json.num c)]

def encodeTraceEvent : TraceEvent → Json
  | .evPrint v => Json.mkObj [("event", Json.str "print"), ("val", Json.num v)]
  | .evAssert ok => Json.mkObj [("event", Json.str "assert"), ("ok", Json.bool ok)]
  | .evPanic c => Json.mkObj [("event", Json.str "panic"), ("code", Json.num c)]
  | .evCall fnId => Json.mkObj [("event", Json.str "call"), ("fnId", Json.num fnId)]
  | .evAssign varId val =>
      Json.mkObj [("event", Json.str "assign"), ("varId", Json.num varId), ("val", Json.num val)]
  | .evDrop varId => Json.mkObj [("event", Json.str "drop"), ("varId", Json.num varId)]
  | .evSinkReinit varId val =>
      Json.mkObj [("event", Json.str "sinkReinit"), ("varId", Json.num varId), ("val", Json.num val)]

def encodeEvalResult (res : Outcome × List TraceEvent) : Json :=
  Json.mkObj [
    ("outcome", encodeOutcome res.1),
    ("trace", Json.arr (res.2.map encodeTraceEvent).toArray)
  ]

def encodeVerdict (name : String) (res : ValidationResult) (expected : Outcome × List TraceEvent) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersion),
        ("name", Json.str name),
        ("status", Json.str "PASS"),
        ("result", encodeEvalResult expected)
      ]
  | .mismatch exp act =>
      Json.mkObj [
        ("schema", Json.str schemaVersion),
        ("name", Json.str name),
        ("status", Json.str "FAIL"),
        ("expected", encodeEvalResult exp),
        ("actual", encodeEvalResult act)
      ]

def encodeDropEvent : DropEvent → Json
  | .evDrop varId => Json.mkObj [("event", Json.str "drop"), ("varId", Json.num varId)]

def encodeDropResult (tr : List DropEvent) : Json :=
  Json.mkObj [
    ("trace", Json.arr (tr.map encodeDropEvent).toArray)
  ]

def encodeDropVerdict (name : String) (res : DropValidationResult) (expected : List DropEvent) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "drop"),
        ("name", Json.str name),
        ("status", Json.str "PASS"),
        ("result", encodeDropResult expected)
      ]
  | .mismatch exp act =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "drop"),
        ("name", Json.str name),
        ("status", Json.str "FAIL"),
        ("expected", encodeDropResult exp),
        ("actual", encodeDropResult act)
      ]

def encodeBceOutcome : BceOutcome → Json
  | .ok => Json.mkObj [("kind", Json.str "ok")]
  | .oobTrap idx len =>
      Json.mkObj [("kind", Json.str "oobTrap"), ("idx", Json.num idx), ("len", Json.num len)]

def encodeBceEvent : BceEvent → Json
  | .evAccess idx => Json.mkObj [("event", Json.str "access"), ("idx", Json.num idx)]

def encodeBceResult (res : BceOutcome × List BceEvent) : Json :=
  Json.mkObj [
    ("outcome", encodeBceOutcome res.1),
    ("trace", Json.arr (res.2.map encodeBceEvent).toArray)
  ]

def encodeBceVerdict (name : String) (res : BceValidationResult) (expected : BceOutcome × List BceEvent) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "bce"),
        ("name", Json.str name),
        ("status", Json.str "PASS"),
        ("result", encodeBceResult expected)
      ]
  | .mismatch exp act =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "bce"),
        ("name", Json.str name),
        ("status", Json.str "FAIL"),
        ("expected", encodeBceResult exp),
        ("actual", encodeBceResult act)
      ]


def encodeCursorGuard (g : CursorGuardSpec) : Json :=
  Json.mkObj [
    ("pos", Json.num g.pos),
    ("margin", Json.num g.margin),
    ("len", Json.num g.len)
  ]

def encodeCursorBceFailure : CursorBceFailure → Json
  | .widthMismatch index op expected actual =>
      Json.mkObj [
        ("reason", Json.str "widthMismatch"),
        ("index", Json.num index),
        ("op", Json.str (encodeCursorAccessOp op)),
        ("expectedWidth", Json.num expected),
        ("actualWidth", Json.num actual)
      ]
  | .guardViolated index pos margin len =>
      Json.mkObj [
        ("reason", Json.str "guardViolated"),
        ("index", Json.num index),
        ("pos", Json.num pos),
        ("margin", Json.num margin),
        ("len", Json.num len)
      ]
  | .offsetOutOfMargin index offset width margin =>
      Json.mkObj [
        ("reason", Json.str "offsetOutOfMargin"),
        ("index", Json.num index),
        ("offset", Json.num offset),
        ("width", Json.num width),
        ("margin", Json.num margin)
      ]

def encodeCursorBceVerdict (name : String) (g : CursorGuardSpec) (accessCount : Nat)
    (res : CursorBceValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "cursor-bce"),
        ("name", Json.str name),
        ("status", Json.str "PASS"),
        ("guard", encodeCursorGuard g),
        ("accessCount", Json.num accessCount)
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV2),
        ("kind", Json.str "cursor-bce"),
        ("name", Json.str name),
        ("status", Json.str "FAIL"),
        ("guard", encodeCursorGuard g),
        ("failure", encodeCursorBceFailure failure)
      ]


def encodeCfgFailure : CfgFailure → Json
  | .emptyFunctions =>
      Json.mkObj [("reason", Json.str "emptyFunctions")]
  | .emptyBlocks fnName =>
      Json.mkObj [("reason", Json.str "emptyBlocks"), ("function", Json.str fnName)]
  | .missingEntry fnName entry =>
      Json.mkObj [("reason", Json.str "missingEntry"), ("function", Json.str fnName), ("entry", Json.num entry)]
  | .unreachableEntry fnName entry =>
      Json.mkObj [("reason", Json.str "unreachableEntry"), ("function", Json.str fnName), ("entry", Json.num entry)]
  | .stateLengthMismatch fnName blockId expected =>
      Json.mkObj [("reason", Json.str "stateLengthMismatch"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("expectedLength", Json.num expected)]
  | .missingSuccessor fnName blockId succId =>
      Json.mkObj [("reason", Json.str "missingSuccessor"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("succId", Json.num succId)]
  | .unreachableSuccessor fnName blockId succId =>
      Json.mkObj [("reason", Json.str "unreachableSuccessor"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("succId", Json.num succId)]
  | .oobSymbol fnName blockId sym symCount =>
      Json.mkObj [("reason", Json.str "oobSymbol"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("sym", Json.num sym), ("symCount", Json.num symCount)]
  | .useAfterMove fnName blockId sym st =>
      Json.mkObj [("reason", Json.str "useAfterMove"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("sym", Json.num sym), ("state", Json.num st.toNat)]
  | .moveAfterMove fnName blockId sym st =>
      Json.mkObj [("reason", Json.str "moveAfterMove"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("sym", Json.num sym), ("state", Json.num st.toNat)]
  | .uninitBufRead fnName blockId sym st =>
      Json.mkObj [("reason", Json.str "uninitBufRead"), ("function", Json.str fnName),
        ("blockId", Json.num blockId), ("sym", Json.num sym), ("state", Json.num st.toNat)]
  | .transferMoveNotLe fnName blockId =>
      Json.mkObj [("reason", Json.str "transferMoveNotLe"), ("function", Json.str fnName), ("blockId", Json.num blockId)]
  | .transferInitNotLe fnName blockId =>
      Json.mkObj [("reason", Json.str "transferInitNotLe"), ("function", Json.str fnName), ("blockId", Json.num blockId)]
  | .edgeMoveNotLe fnName fromBlock toBlock =>
      Json.mkObj [("reason", Json.str "edgeMoveNotLe"), ("function", Json.str fnName),
        ("fromBlock", Json.num fromBlock), ("toBlock", Json.num toBlock)]
  | .edgeInitNotLe fnName fromBlock toBlock =>
      Json.mkObj [("reason", Json.str "edgeInitNotLe"), ("function", Json.str fnName),
        ("fromBlock", Json.num fromBlock), ("toBlock", Json.num toBlock)]

def encodeCfgVerdict (w : CfgWitness) (res : CfgValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "cfg"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "cfg"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeCfgFailure failure)
      ]

def encodeCoreIrFailure : CoreIrFailure → Json
  | .emptyFunctions =>
      Json.mkObj [("reason", Json.str "emptyFunctions")]
  | .emptyFunctionName =>
      Json.mkObj [("reason", Json.str "emptyFunctionName")]
  | .emptyMangledName fnName =>
      Json.mkObj [("reason", Json.str "emptyMangledName"), ("function", Json.str fnName)]
  | .emptyCoreOps fnName surfCount =>
      Json.mkObj [("reason", Json.str "emptyCoreOps"), ("function", Json.str fnName),
        ("surfaceOpCount", Json.num surfCount)]
  | .invalidMatchEnum fnName enumName =>
      Json.mkObj [("reason", Json.str "invalidMatchEnum"), ("function", Json.str fnName),
        ("enumName", Json.str enumName)]
  | .invalidTryCatch fnName =>
      Json.mkObj [("reason", Json.str "invalidTryCatch"), ("function", Json.str fnName)]
  | .invalidClosureEnv fnName closureName =>
      Json.mkObj [("reason", Json.str "invalidClosureEnv"), ("function", Json.str fnName),
        ("closureName", Json.str closureName)]
  | .invalidMonomorph fnName instName =>
      Json.mkObj [("reason", Json.str "invalidMonomorph"), ("function", Json.str fnName),
        ("instanceName", Json.str instName)]
  | .nonMonotoneTopoOrder fnName prevIdx currIdx =>
      Json.mkObj [("reason", Json.str "nonMonotoneTopoOrder"), ("function", Json.str fnName),
        ("prevIndex", Json.num prevIdx), ("currIndex", Json.num currIdx)]
  | .conflictingMonomorphInstance fnName instName =>
      Json.mkObj [("reason", Json.str "conflictingMonomorphInstance"), ("function", Json.str fnName),
        ("instanceName", Json.str instName)]
  | .invalidAnfSeq fnName evalOrder bindingCount =>
      Json.mkObj [("reason", Json.str "invalidAnfSeq"), ("function", Json.str fnName),
        ("evalOrder", Json.str evalOrder), ("bindingCount", Json.num bindingCount)]

def encodeCoreIrVerdict (w : CoreIrWitness) (res : CoreIrValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "core-ir"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "core-ir"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeCoreIrFailure failure)
      ]

def encodeC23Failure : C23Failure → Json
  | .missingStdC23Flag =>
      Json.mkObj [("reason", Json.str "missingStdC23Flag")]
  | .missingWrapvFlag =>
      Json.mkObj [("reason", Json.str "missingWrapvFlag")]
  | .emptyFunctions =>
      Json.mkObj [("reason", Json.str "emptyFunctions")]
  | .emptyFunctionName =>
      Json.mkObj [("reason", Json.str "emptyFunctionName")]
  | .wrapvDisabled fnName =>
      Json.mkObj [("reason", Json.str "wrapvDisabled"), ("function", Json.str fnName)]
  | .rawUnalignedDerefDetected fnName count =>
      Json.mkObj [("reason", Json.str "rawUnalignedDerefDetected"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .signedOverflowUbDetected fnName count =>
      Json.mkObj [("reason", Json.str "signedOverflowUbDetected"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .uninitReadDetected fnName count =>
      Json.mkObj [("reason", Json.str "uninitReadDetected"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .danglingEscapeDetected fnName count =>
      Json.mkObj [("reason", Json.str "danglingEscapeDetected"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .invalidStackFrame fnName slot =>
      Json.mkObj [("reason", Json.str "invalidStackFrame"), ("function", Json.str fnName),
        ("slot", Json.str slot)]
  | .invalidArithWrapv fnName coreOp =>
      Json.mkObj [("reason", Json.str "invalidArithWrapv"), ("function", Json.str fnName),
        ("coreOp", Json.str coreOp)]
  | .invalidMemcpyFixed fnName widthBytes =>
      Json.mkObj [("reason", Json.str "invalidMemcpyFixed"), ("function", Json.str fnName),
        ("widthBytes", Json.num widthBytes)]
  | .invalidBoundsAccess fnName =>
      Json.mkObj [("reason", Json.str "invalidBoundsAccess"), ("function", Json.str fnName)]
  | .invalidStackRead fnName slot =>
      Json.mkObj [("reason", Json.str "invalidStackRead"), ("function", Json.str fnName),
        ("slot", Json.str slot)]

def encodeC23Verdict (w : C23Witness) (res : C23ValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "c23-refinement"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "c23-refinement"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeC23Failure failure)
      ]

def encodeFlattenFailure : FlattenFailure → Json
  | .emptyFunctions =>
      Json.mkObj [("reason", Json.str "emptyFunctions")]
  | .noFlattenAnnotatedFunction =>
      Json.mkObj [("reason", Json.str "noFlattenAnnotatedFunction")]
  | .emptyFunctionName =>
      Json.mkObj [("reason", Json.str "emptyFunctionName")]
  | .escapeBlocker fnName escMax =>
      Json.mkObj [("reason", Json.str "escapeBlocker"), ("function", Json.str fnName),
        ("escapeMax", Json.str escMax.toString)]
  | .symbolEscapeBlocker fnName symName esc =>
      Json.mkObj [("reason", Json.str "symbolEscapeBlocker"), ("function", Json.str fnName),
        ("symbol", Json.str symName), ("escape", Json.str esc.toString)]
  | .aliasingBlocker fnName =>
      Json.mkObj [("reason", Json.str "aliasingBlocker"), ("function", Json.str fnName)]
  | .indirectCallBlocker fnName count =>
      Json.mkObj [("reason", Json.str "indirectCallBlocker"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .topIntervalBlocker fnName count =>
      Json.mkObj [("reason", Json.str "topIntervalBlocker"), ("function", Json.str fnName),
        ("count", Json.num count)]
  | .effectBarrierBlocker fnName mask =>
      Json.mkObj [("reason", Json.str "effectBarrierBlocker"), ("function", Json.str fnName),
        ("effectMask", Json.num mask)]
  | .residualAssertBlocker fnName count =>
      Json.mkObj [("reason", Json.str "residualAssertBlocker"), ("function", Json.str fnName),
        ("count", Json.num count)]

def encodeFlattenVerdict (w : FlattenWitness) (res : FlattenValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "flatten-audit"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "flatten-audit"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeFlattenFailure failure)
      ]


def encodeBorrowSliceFailure : FermixFormal.BorrowSlice.BorrowSliceFailure → Json
  | .emptyFunctions =>
      Json.mkObj [("reason", Json.str "emptyFunctions")]
  | .emptyFunctionName =>
      Json.mkObj [("reason", Json.str "emptyFunctionName")]
  | .emptyParamName fnName =>
      Json.mkObj [("reason", Json.str "emptyParamName"), ("function", Json.str fnName)]
  | .mutatedInParam fnName paramName =>
      Json.mkObj [("reason", Json.str "mutatedInParam"), ("function", Json.str fnName),
        ("param", Json.str paramName)]
  | .flattenLargeByVal fnName paramName sizeBytes =>
      Json.mkObj [("reason", Json.str "flattenLargeByVal"), ("function", Json.str fnName),
        ("param", Json.str paramName), ("sizeBytes", Json.num sizeBytes)]
  | .emptyCalleeName fnName =>
      Json.mkObj [("reason", Json.str "emptyCalleeName"), ("function", Json.str fnName)]
  | .aliasingConflict fnName callee root =>
      Json.mkObj [("reason", Json.str "aliasingConflict"), ("function", Json.str fnName),
        ("callee", Json.str callee), ("root", Json.num root)]
  | .emptySliceName fnName =>
      Json.mkObj [("reason", Json.str "emptySliceName"), ("function", Json.str fnName)]
  | .escapingSliceView fnName sliceName =>
      Json.mkObj [("reason", Json.str "escapingSliceView"), ("function", Json.str fnName),
        ("slice", Json.str sliceName)]

def encodeBorrowSliceVerdict (w : FermixFormal.BorrowSlice.BorrowSliceWitness)
    (res : FermixFormal.BorrowSlice.BorrowSliceValidationResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "borrow-slice"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "borrow-slice"),
        ("source", Json.str w.source),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeBorrowSliceFailure failure)
      ]


def encodeCrossCheckFailure : FermixFormal.SourceCrossCheck.CrossCheckFailure → Json
  | .noFlattenFunctionsInWitness =>
      Json.mkObj [("reason", Json.str "noFlattenFunctionsInWitness")]
  | .omittedFlattenFnInWitness fnName =>
      Json.mkObj [("reason", Json.str "omittedFlattenFnInWitness"), ("function", Json.str fnName)]
  | .phantomFlattenFnInWitness fnName =>
      Json.mkObj [("reason", Json.str "phantomFlattenFnInWitness"), ("function", Json.str fnName)]
  | .paramModeMismatch fnName fmxModes witModes =>
      Json.mkObj [
        ("reason", Json.str "paramModeMismatch"),
        ("function", Json.str fnName),
        ("fmxModes", Json.arr (fmxModes.map (fun m => Json.str m.toString)).toArray),
        ("witnessModes", Json.arr (witModes.map (fun m => Json.str m.toString)).toArray)
      ]
  | .forbiddenCDefine macroName =>
      Json.mkObj [("reason", Json.str "forbiddenCDefine"), ("macro", Json.str macroName)]
  | .forbiddenCDefineAlias macroName targetIdent =>
      Json.mkObj [("reason", Json.str "forbiddenCDefineAlias"), ("macro", Json.str macroName),
        ("target", Json.str targetIdent)]
  | .missingCFunction fnName =>
      Json.mkObj [("reason", Json.str "missingCFunction"), ("function", Json.str fnName)]
  | .forbiddenTrapInCBody fnName ident =>
      Json.mkObj [("reason", Json.str "forbiddenTrapInCBody"), ("function", Json.str fnName),
        ("ident", Json.str ident)]
  | .forbiddenAsmInCBody fnName ident =>
      Json.mkObj [("reason", Json.str "forbiddenAsmInCBody"), ("function", Json.str fnName),
        ("ident", Json.str ident)]
  | .forbiddenGotoInCBody fnName =>
      Json.mkObj [("reason", Json.str "forbiddenGotoInCBody"), ("function", Json.str fnName)]
  | .indirectFnPtrCall fnName =>
      Json.mkObj [("reason", Json.str "indirectFnPtrCall"), ("function", Json.str fnName)]
  | .undeclaredRawFfiCall fnName callee =>
      Json.mkObj [("reason", Json.str "undeclaredRawFfiCall"), ("function", Json.str fnName),
        ("callee", Json.str callee)]
  | .guardSkeletonMismatch fnName fmxGuards cGuards =>
      Json.mkObj [("reason", Json.str "guardSkeletonMismatch"), ("function", Json.str fnName),
        ("fmxGuards", Json.num fmxGuards), ("cGuards", Json.num cGuards)]
  | .deferSkeletonMismatch fnName fmxDefers expDefers =>
      Json.mkObj [("reason", Json.str "deferSkeletonMismatch"), ("function", Json.str fnName),
        ("fmxDefers", Json.num fmxDefers), ("expectedDefers", Json.num expDefers)]
  | .returnSkeletonMismatch fnName fmxReturns cReturns =>
      Json.mkObj [("reason", Json.str "returnSkeletonMismatch"), ("function", Json.str fnName),
        ("fmxReturns", Json.num fmxReturns), ("cReturns", Json.num cReturns)]
  | .unguardedUnsignedSubIndex fnName idxVar subConst =>
      Json.mkObj [
        ("reason", Json.str "unguardedUnsignedSubIndex"),
        ("function", Json.str fnName),
        ("indexVar", Json.str idxVar),
        ("subConst", Json.num subConst),
        ("message", Json.str s!"unsigned subtraction index '{idxVar} - {subConst}' in @flatten function '{fnName}' lacks a dominating lower-bound guard ({idxVar} >= {subConst})")
      ]
  | .preambleManifestBadSchema schema =>
      Json.mkObj [("reason", Json.str "preambleManifestBadSchema"), ("schema", Json.str schema)]
  | .preambleManifestBadVersion version =>
      Json.mkObj [("reason", Json.str "preambleManifestBadVersion"), ("version", Json.num version)]
  | .preambleManifestBadAbi abi =>
      Json.mkObj [("reason", Json.str "preambleManifestBadAbi"), ("compilerAbi", Json.str abi)]
  | .preambleManifestBadChecksum declared computed =>
      Json.mkObj [
        ("reason", Json.str "preambleManifestBadChecksum"),
        ("declared", Json.str declared),
        ("computed", Json.str computed)
      ]
  | .preambleManifestEmpty =>
      Json.mkObj [("reason", Json.str "preambleManifestEmpty")]
  | .preambleManifestInvalidEntry macroName =>
      Json.mkObj [("reason", Json.str "preambleManifestInvalidEntry"), ("macro", Json.str macroName)]

def encodeCrossCheckVerdict (w : FermixFormal.SourceCrossCheck.CrossCheckWitness)
    (sourcePath cOutPath : String)
    (res : FermixFormal.SourceCrossCheck.CrossCheckResult) : Json :=
  match res with
  | .ok =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "source-cross-check"),
        ("source", Json.str sourcePath),
        ("cOut", Json.str cOutPath),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "PASS")
      ]
  | .invalid failure =>
      Json.mkObj [
        ("schema", Json.str schemaVersionV3),
        ("kind", Json.str "source-cross-check"),
        ("source", Json.str sourcePath),
        ("cOut", Json.str cOutPath),
        ("functionCount", Json.num w.functions.length),
        ("status", Json.str "FAIL"),
        ("failure", encodeCrossCheckFailure failure)
      ]

/-! ## 5. Built-in Self-Test Suite (`--self-test`) -/

inductive SelfTestPayload where
  | v1 (surface : SurfStmt) (lowered : CoreStmt)
  | v2Drop (surface : DropSurfStmt) (lowered : DropCoreStmt)
  | v2Bce (surface : BceSurfStmt) (lowered : BceCoreStmt)
  | v2CursorBce (guard : CursorGuardSpec) (accesses : List CursorAccessSpec)
  | v3Cfg (witness : CfgWitness)
  | v3CoreIr (witness : CoreIrWitness)
  | v3C23 (witness : C23Witness)
  | v3FlattenAudit (witness : FlattenWitness)
  | v3BorrowSlice (witness : FermixFormal.BorrowSlice.BorrowSliceWitness)
  | v3SourceCrossCheck (fmxSrc : String) (cSrc : String) (witness : FermixFormal.SourceCrossCheck.CrossCheckWitness)

structure SelfTestCase where
  name : String
  expectPass : Bool
  payload : SelfTestPayload

def SelfTestCase.runIsOk (tc : SelfTestCase) : Bool :=
  match tc.payload with
  | .v1 surf core => (validateWitness surf core).isOk
  | .v2Drop surf core => (validateDropWitness surf core).isOk
  | .v2Bce surf core => (validateBceWitness surf core).isOk
  | .v2CursorBce guard accesses => (validateCursorBceWitness guard accesses).isOk
  | .v3Cfg w => (validateCfgWitness w).isOk
  | .v3CoreIr w => (validateCoreIrWitness w).isOk
  | .v3C23 w => (validateC23Witness w).isOk
  | .v3FlattenAudit w => (validateFlattenWitness w).isOk
  | .v3BorrowSlice w => (FermixFormal.BorrowSlice.validateBorrowSliceWitness w).isOk
  | .v3SourceCrossCheck fmxSrc cSrc w => (FermixFormal.SourceCrossCheck.crossCheckSourceAndC fmxSrc cSrc w).isOk

def selfTestCases : List SelfTestCase :=
  -- fmx-tv-v1 programs
  let inlineDeferSurf : SurfStmt :=
    .seq (.defer (.builtinPrint 42)) (.seq (.builtinPrint 1) (.retOk 0))
  let blockDeferSurf : SurfStmt :=
    .seq (.defer (.block (.builtinPrint 42))) (.seq (.builtinPrint 1) (.retOk 0))
  let errdeferErrSurf : SurfStmt :=
    .seq (.errdefer (.builtinPrint 99)) (.retErr 7)
  let errdeferOkSurf : SurfStmt :=
    .seq (.errdefer (.builtinPrint 99)) (.retOk 0)
  let nestedLifoErrSurf : SurfStmt :=
    .block (
      .seq (.defer (.builtinPrint 1)) (
        .seq (.errdefer (.builtinPrint 2)) (
          .block (
            .seq (.defer (.builtinPrint 3)) (
              .seq (.errdefer (.builtinPrint 4)) (
                .retErr 9))))))
  let nestedLifoOkSurf : SurfStmt :=
    .block (
      .seq (.defer (.builtinPrint 1)) (
        .seq (.errdefer (.builtinPrint 2)) (
          .block (
            .seq (.defer (.builtinPrint 3)) (
              .seq (.errdefer (.builtinPrint 4)) (
                .retOk 0))))))
  let sinkReinitDeferSurf : SurfStmt :=
    .seq (.defer (.builtinPrint 77)) (.seq (.sinkReinit 0 10) (.retOk 0))
  let ifDeferAssertSurf : SurfStmt :=
    .ifThenElse true
      (.seq (.defer (.builtinPrint 5)) (.builtinAssert true))
      (.builtinPanic 99)
  let twoDefersSurf : SurfStmt :=
    .seq (.defer (.builtinPrint 1)) (.seq (.defer (.builtinPrint 2)) (.retOk 0))
  -- fmx-tv-v2 drop programs
  let dropCondMoveTrueSurf : DropSurfStmt :=
    .seq (.varDecl 0) (.branch true (.sinkMove 0) .skip)
  let dropCondMoveFalseSurf : DropSurfStmt :=
    .seq (.varDecl 0) (.branch false (.sinkMove 0) .skip)
  let dropOverwriteLiveSurf : DropSurfStmt :=
    .seq (.varDecl 0) (.overwrite 0)
  let dropLifoSurf : DropSurfStmt :=
    .seq (.varDecl 0) (.seq (.varDecl 1) (.branch false (.sinkMove 1) .skip))
  -- fmx-tv-v2 bce programs
  let bceGuardedInBoundsSurf : BceSurfStmt :=
    .ifBoundLeLen 3 4 (.checkedLoop 3 4)
  let bceGuardedSkippedSurf : BceSurfStmt :=
    .ifBoundLeLen 5 3 (.checkedLoop 5 3)
  let bceGuardedIdxSurf : BceSurfStmt :=
    .ifBoundLeLen 3 4 (.checkedIdx 2 4)
  [
    -- v1 Positive cases: must PASS
    { name := "pos_inline_defer_print", expectPass := true,
      payload := .v1 inlineDeferSurf (lowerProgram inlineDeferSurf) },
    { name := "pos_block_defer_print", expectPass := true,
      payload := .v1 blockDeferSurf (lowerProgram blockDeferSurf) },
    { name := "pos_errdefer_on_err", expectPass := true,
      payload := .v1 errdeferErrSurf (lowerProgram errdeferErrSurf) },
    { name := "pos_errdefer_on_ok", expectPass := true,
      payload := .v1 errdeferOkSurf (lowerProgram errdeferOkSurf) },
    { name := "pos_nested_lifo_defer_errdefer_err", expectPass := true,
      payload := .v1 nestedLifoErrSurf (lowerProgram nestedLifoErrSurf) },
    { name := "pos_nested_lifo_defer_errdefer_ok", expectPass := true,
      payload := .v1 nestedLifoOkSurf (lowerProgram nestedLifoOkSurf) },
    { name := "pos_sink_reinit_with_defer", expectPass := true,
      payload := .v1 sinkReinitDeferSurf (lowerProgram sinkReinitDeferSurf) },
    { name := "pos_if_defer_assert", expectPass := true,
      payload := .v1 ifDeferAssertSurf (lowerProgram ifDeferAssertSurf) },
    -- v1 Negative cases: must FAIL
    { name := "neg_dropped_defer_print", expectPass := false,
      payload := .v1 inlineDeferSurf (.seq (.builtinPrint 1) (.retOk 0)) },
    { name := "neg_swapped_lifo_order", expectPass := false,
      payload := .v1 twoDefersSurf (.seq (.builtinPrint 1) (.seq (.builtinPrint 2) (.retOk 0))) },
    { name := "neg_errdefer_fires_on_retOk", expectPass := false,
      payload := .v1 errdeferOkSurf (.seq (.builtinPrint 99) (.retOk 0)) },
    { name := "neg_missing_sink_reinit", expectPass := false,
      payload := .v1 sinkReinitDeferSurf (.seq (.assign 0 10) (.seq (.builtinPrint 77) (.retOk 0))) },
    { name := "neg_wrong_return_outcome", expectPass := false,
      payload := .v1 errdeferErrSurf (.seq (.builtinPrint 99) (.retOk 7)) },
    -- v2 Drop Positive cases: must PASS
    { name := "pos_v2_drop_cond_move_taken", expectPass := true,
      payload := .v2Drop dropCondMoveTrueSurf (lowerDropProgram dropCondMoveTrueSurf) },
    { name := "pos_v2_drop_cond_move_not_taken", expectPass := true,
      payload := .v2Drop dropCondMoveFalseSurf (lowerDropProgram dropCondMoveFalseSurf) },
    { name := "pos_v2_drop_overwrite_live", expectPass := true,
      payload := .v2Drop dropOverwriteLiveSurf (lowerDropProgram dropOverwriteLiveSurf) },
    { name := "pos_v2_drop_lifo_order", expectPass := true,
      payload := .v2Drop dropLifoSurf (lowerDropProgram dropLifoSurf) },
    -- v2 Drop Negative cases: must FAIL
    { name := "neg_v2_drop_double_drop_after_move", expectPass := false,
      payload := .v2Drop dropCondMoveTrueSurf
        (.seq (.flagSet 0) (.seq (.branch true .skip .skip) (.ifFlagDrop 0))) },
    { name := "neg_v2_drop_missed_scope_drop", expectPass := false,
      payload := .v2Drop dropCondMoveFalseSurf
        (.seq (.flagSet 0) (.branch false (.flagClear 0) .skip)) },
    -- v2 BCE Positive cases: must PASS
    { name := "pos_v2_bce_guarded_loop_in_bounds", expectPass := true,
      payload := .v2Bce bceGuardedInBoundsSurf (lowerBceStmt bceGuardedInBoundsSurf) },
    { name := "pos_v2_bce_guarded_loop_skipped", expectPass := true,
      payload := .v2Bce bceGuardedSkippedSurf (lowerBceStmt bceGuardedSkippedSurf) },
    { name := "pos_v2_bce_guarded_idx", expectPass := true,
      payload := .v2Bce bceGuardedIdxSurf (lowerBceStmt bceGuardedIdxSurf) },
    -- v2 BCE Negative cases: must FAIL
    { name := "neg_v2_bce_unguarded_oob_loop", expectPass := false,
      payload := .v2Bce (.checkedLoop 4 3) (.uncheckedLoop 4) },
    { name := "neg_v2_bce_elided_guard_oob_loop", expectPass := false,
      payload := .v2Bce (.ifBoundLeLen 4 3 (.checkedLoop 4 3)) (.uncheckedLoop 4) },
    -- v2 Cursor-BCE Positive cases: must PASS
    { name := "pos_v2_cursor_bce_all_intrinsics", expectPass := true,
      payload := .v2CursorBce { pos := 0, margin := 16, len := 64 }
        [ { op := .idx, offset := 0, width := 1, elided := true },
          { op := .loadU16Le, offset := 2, width := 2, elided := true },
          { op := .loadU32Le, offset := 4, width := 4, elided := true },
          { op := .loadU64Le, offset := 8, width := 8, elided := true },
          { op := .copy8, offset := 0, width := 8, elided := true },
          { op := .copy16, offset := 0, width := 16, elided := true } ] },
    { name := "pos_v2_cursor_bce_non_elided_safe", expectPass := true,
      payload := .v2CursorBce { pos := 60, margin := 16, len := 64 }
        [ { op := .loadU64Le, offset := 20, width := 8, elided := false } ] },
    -- v2 Cursor-BCE Negative cases: must FAIL
    { name := "neg_v2_cursor_bce_oob_load_u64_le", expectPass := false,
      payload := .v2CursorBce { pos := 0, margin := 16, len := 64 }
        [ { op := .loadU64Le, offset := 10, width := 8, elided := true } ] },
    { name := "neg_v2_cursor_bce_violated_guard", expectPass := false,
      payload := .v2CursorBce { pos := 56, margin := 16, len := 64 }
        [ { op := .loadU64Le, offset := 0, width := 8, elided := true } ] },
    { name := "neg_v2_cursor_bce_width_mismatch", expectPass := false,
      payload := .v2CursorBce { pos := 0, margin := 16, len := 64 }
        [ { op := .loadU64Le, offset := 0, width := 4, elided := true } ] },
    -- v3 CFG Positive cases: must PASS
    { name := "pos_v3_cfg_branch_join_and_buf_fill", expectPass := true,
      payload := .v3Cfg {
        source := "self_test_cfg.fmx",
        functions := [{
          name := "cfg_ok", entry := 0,
          symbols := [
            { id := 0, name := "x", isDrop := true, isUninitBuf := false, bufLen := 0 },
            { id := 1, name := "buf", isDrop := false, isUninitBuf := true, bufLen := 16 }
          ],
          blocks := [
            { id := 0, reachable := true, terminator := "branch", succs := [1, 2],
              moveIn := [.unreached, .unreached], moveOut := [.owned, .owned],
              initIn := [.unreached, .unreached], initOut := [.init, .uninit],
              ops := [.decl 0, .decl 1] },
            { id := 1, reachable := true, terminator := "jump", succs := [3],
              moveIn := [.owned, .owned], moveOut := [.moved, .owned],
              initIn := [.init, .uninit], initOut := [.init, .init],
              ops := [.move 0, .bufFill 1, .bufRead 1] },
            { id := 2, reachable := true, terminator := "jump", succs := [3],
              moveIn := [.owned, .owned], moveOut := [.owned, .owned],
              initIn := [.init, .uninit], initOut := [.init, .init],
              ops := [.use 0, .bufFill 1] },
            { id := 3, reachable := true, terminator := "return", succs := [],
              moveIn := [.maybeMoved, .owned], moveOut := [.owned, .owned],
              initIn := [.init, .init], initOut := [.init, .init],
              ops := [.assign 0, .use 0, .bufRead 1] }
          ]
        }]
      } },
    -- v3 CFG Negative cases: must FAIL
    { name := "neg_v3_cfg_use_after_move", expectPass := false,
      payload := .v3Cfg {
        source := "self_test_cfg_uam.fmx",
        functions := [{
          name := "cfg_uam", entry := 0,
          symbols := [{ id := 0, name := "x", isDrop := true, isUninitBuf := false, bufLen := 0 }],
          blocks := [{
            id := 0, reachable := true, terminator := "return", succs := [],
            moveIn := [.unreached], moveOut := [.moved],
            initIn := [.unreached], initOut := [.init],
            ops := [.decl 0, .move 0, .use 0]
          }]
        }]
      } },
    { name := "neg_v3_cfg_uninit_buf_read", expectPass := false,
      payload := .v3Cfg {
        source := "self_test_cfg_ubuf.fmx",
        functions := [{
          name := "cfg_ubuf", entry := 0,
          symbols := [{ id := 0, name := "buf", isDrop := false, isUninitBuf := true, bufLen := 32 }],
          blocks := [{
            id := 0, reachable := true, terminator := "return", succs := [],
            moveIn := [.unreached], moveOut := [.owned],
            initIn := [.unreached], initOut := [.uninit],
            ops := [.decl 0, .bufRead 0]
          }]
        }]
      } },
    -- v3 Core-IR Positive cases: must PASS
    { name := "pos_v3_core_ir_all_four_passes", expectPass := true,
      payload := .v3CoreIr {
        source := "self_test_core_ir.fmx",
        functions := [{
          name := "pipeline", isGenericInstance := true, mangledName := "pipeline__i64",
          loweringSteps := [
            .matchEnum "Opt" 2 2 false true,
            .tryCatch 2 1 1 true,
            .closureEnv "__closure_0" ["x"] false 1,
            .monomorph "id" ["i64"] "id__i64" 0,
            .monomorph "id" ["u64"] "id__u64" 1
          ],
          surfaceOpCount := 5, coreOpCount := 5
        }]
      } },
    -- v3 Core-IR Negative cases: must FAIL
    { name := "neg_v3_core_ir_non_exhaustive_match", expectPass := false,
      payload := .v3CoreIr {
        source := "self_test_core_ir_bad.fmx",
        functions := [{
          name := "bad_match", isGenericInstance := false, mangledName := "bad_match",
          loweringSteps := [.matchEnum "Opt" 2 1 false true],
          surfaceOpCount := 2, coreOpCount := 2
        }]
      } },
    { name := "neg_v3_core_ir_escaping_closure", expectPass := false,
      payload := .v3CoreIr {
        source := "self_test_core_ir_esc.fmx",
        functions := [{
          name := "bad_closure", isGenericInstance := false, mangledName := "bad_closure",
          loweringSteps := [.closureEnv "__closure_0" ["x"] true 1],
          surfaceOpCount := 2, coreOpCount := 2
        }]
      } },
    { name := "pos_v3_core_ir_anf_seq", expectPass := true,
      payload := .v3CoreIr {
        source := "self_test_core_ir_anf_seq.fmx",
        functions := [{
          name := "anf_ok", isGenericInstance := false, mangledName := "anf_ok",
          loweringSteps := [.anfSeq "left-to-right" 3],
          surfaceOpCount := 3, coreOpCount := 3
        }]
      } },
    { name := "neg_v3_core_ir_invalid_anf_eval_order", expectPass := false,
      payload := .v3CoreIr {
        source := "self_test_core_ir_bad_anf_order.fmx",
        functions := [{
          name := "bad_anf_order", isGenericInstance := false, mangledName := "bad_anf_order",
          loweringSteps := [.anfSeq "right-to-left" 2],
          surfaceOpCount := 2, coreOpCount := 2
        }]
      } },
    { name := "neg_v3_core_ir_zero_anf_bindings", expectPass := false,
      payload := .v3CoreIr {
        source := "self_test_core_ir_zero_anf.fmx",
        functions := [{
          name := "bad_anf_zero", isGenericInstance := false, mangledName := "bad_anf_zero",
          loweringSteps := [.anfSeq "left-to-right" 0],
          surfaceOpCount := 2, coreOpCount := 2
        }]
      } },
    -- v3 C23-Refinement Positive case: must PASS
    { name := "pos_v3_c23_refinement_all_ops", expectPass := true,
      payload := .v3C23 {
        source := "self_test_c23.fmx",
        compilerFlags := ["-std=c23", "-fwrapv"],
        functions := [{
          name := "kernel_step", wrapvEnabled := true,
          stackFrames := [{
            slot := "x", sizeBytes := 8, alignBytes := 8,
            initBeforeRead := true, escapesFrame := false
          }],
          ops := [
            .arithWrapv "add_i64" "(a + b)" true,
            .memcpyFixed 8 false true true,
            .boundsAccess true true,
            .stackRead "x" true
          ],
          rawUnalignedDerefCount := 0, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    -- v3 C23-Refinement Negative cases: must FAIL
    { name := "neg_v3_c23_missing_wrapv", expectPass := false,
      payload := .v3C23 {
        source := "self_test_c23_no_wrapv.fmx",
        compilerFlags := ["-std=c23"],
        functions := [{
          name := "f", wrapvEnabled := true,
          stackFrames := [],
          ops := [.arithWrapv "add_i64" "(a + b)" true],
          rawUnalignedDerefCount := 0, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    { name := "neg_v3_c23_raw_unaligned_deref", expectPass := false,
      payload := .v3C23 {
        source := "self_test_c23_unaligned.fmx",
        compilerFlags := ["-std=c23", "-fwrapv"],
        functions := [{
          name := "f", wrapvEnabled := true,
          stackFrames := [],
          ops := [.memcpyFixed 8 false true true],
          rawUnalignedDerefCount := 1, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    { name := "neg_v3_c23_unguarded_memcpy_fixed", expectPass := false,
      payload := .v3C23 {
        source := "self_test_c23_memcpy.fmx",
        compilerFlags := ["-std=c23", "-fwrapv"],
        functions := [{
          name := "f", wrapvEnabled := true,
          stackFrames := [],
          ops := [.memcpyFixed 8 false false true],
          rawUnalignedDerefCount := 0, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    { name := "neg_v3_c23_uninit_stack_read", expectPass := false,
      payload := .v3C23 {
        source := "self_test_c23_uninit.fmx",
        compilerFlags := ["-std=c23", "-fwrapv"],
        functions := [{
          name := "f", wrapvEnabled := true,
          stackFrames := [{
            slot := "x", sizeBytes := 8, alignBytes := 8,
            initBeforeRead := true, escapesFrame := false
          }],
          ops := [.stackRead "x" false],
          rawUnalignedDerefCount := 0, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    { name := "neg_v3_c23_escaping_stack_slot", expectPass := false,
      payload := .v3C23 {
        source := "self_test_c23_escape.fmx",
        compilerFlags := ["-std=c23", "-fwrapv"],
        functions := [{
          name := "f", wrapvEnabled := true,
          stackFrames := [{
            slot := "x", sizeBytes := 8, alignBytes := 8,
            initBeforeRead := true, escapesFrame := true
          }],
          ops := [],
          rawUnalignedDerefCount := 0, signedOverflowUbCount := 0,
          uninitReadCount := 0, danglingEscapeCount := 0
        }]
      } },
    -- v3 Flatten-Audit Positive case: must PASS (includes non-annotated helper)
    { name := "pos_v3_flatten_audit_clean_and_helper", expectPass := true,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_ok.fmx",
        functions := [
          {
            name := "hot_kernel", flattenAnnotated := true,
            escapeMax := .noEscape, aliasingDisjoint := true,
            indirectCallCount := 0, topIntervalCount := 0,
            residualAssertCount := 0, effectMask := 0,
            symbols := [{ name := "x", escape := .noEscape }, { name := "acc", escape := .noEscape }]
          },
          {
            name := "cold_helper", flattenAnnotated := false,
            escapeMax := .globalEscape, aliasingDisjoint := false,
            indirectCallCount := 2, topIntervalCount := 1,
            residualAssertCount := 1, effectMask := 3,
            symbols := [{ name := "p", escape := .globalEscape }]
          }
        ]
      } },
    -- v3 Flatten-Audit Negative cases: must FAIL
    { name := "neg_v3_flatten_audit_escape_blocker", expectPass := false,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_esc.fmx",
        functions := [{
          name := "f", flattenAnnotated := true,
          escapeMax := .argEscape, aliasingDisjoint := true,
          indirectCallCount := 0, topIntervalCount := 0,
          residualAssertCount := 0, effectMask := 0,
          symbols := [{ name := "x", escape := .noEscape }]
        }]
      } },
    { name := "neg_v3_flatten_audit_aliasing_blocker", expectPass := false,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_alias.fmx",
        functions := [{
          name := "f", flattenAnnotated := true,
          escapeMax := .noEscape, aliasingDisjoint := false,
          indirectCallCount := 0, topIntervalCount := 0,
          residualAssertCount := 0, effectMask := 0,
          symbols := [{ name := "x", escape := .noEscape }]
        }]
      } },
    { name := "neg_v3_flatten_audit_indirect_call_blocker", expectPass := false,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_indirect.fmx",
        functions := [{
          name := "f", flattenAnnotated := true,
          escapeMax := .noEscape, aliasingDisjoint := true,
          indirectCallCount := 1, topIntervalCount := 0,
          residualAssertCount := 0, effectMask := 0,
          symbols := [{ name := "x", escape := .noEscape }]
        }]
      } },
    { name := "neg_v3_flatten_audit_top_interval_blocker", expectPass := false,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_top.fmx",
        functions := [{
          name := "f", flattenAnnotated := true,
          escapeMax := .noEscape, aliasingDisjoint := true,
          indirectCallCount := 0, topIntervalCount := 1,
          residualAssertCount := 0, effectMask := 0,
          symbols := [{ name := "i", escape := .noEscape }]
        }]
      } },
    { name := "neg_v3_flatten_audit_effect_and_assert_blocker", expectPass := false,
      payload := .v3FlattenAudit {
        source := "self_test_flatten_eff.fmx",
        functions := [{
          name := "f", flattenAnnotated := true,
          escapeMax := .noEscape, aliasingDisjoint := true,
          indirectCallCount := 0, topIntervalCount := 0,
          residualAssertCount := 1, effectMask := 2,
          symbols := [{ name := "x", escape := .noEscape }]
        }]
      } },
    -- v3 Borrow-Slice Positive case: must PASS (in x in shared reads, non-escaping Slice, @flatten byVal <= 64)
    { name := "pos_v3_borrow_slice_shared_read_and_flatten_ok", expectPass := true,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_slice_ok.fmx",
        functions := [
          {
            name := "hot_dot", flattenAnnotated := true,
            params := [
              { name := "a", mode := .inBorrow, sizeBytes := 256, mutated := false },
              { name := "b", mode := .inBorrow, sizeBytes := 256, mutated := false },
              { name := "n", mode := .byVal, sizeBytes := 8, mutated := false }
            ],
            callSites := [
              { callee := "sum_pair", args := [⟨0, .param .inBorrow⟩, ⟨0, .param .inBorrow⟩] },
              { callee := "scan", args := [⟨0, .param .inBorrow⟩, ⟨0, .slice .readSlice⟩] }
            ],
            slices := [{ name := "win", root := 0, kind := .readSlice, escapesScope := false }]
          },
          {
            name := "cold_helper", flattenAnnotated := false,
            params := [{ name := "big", mode := .byVal, sizeBytes := 128, mutated := false }],
            callSites := [], slices := []
          }
        ]
      } },
    -- v3 Borrow-Slice Negative cases: must FAIL
    { name := "neg_v3_borrow_slice_mutated_in_param", expectPass := false,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_mut_in.fmx",
        functions := [{
          name := "f", flattenAnnotated := false,
          params := [{ name := "x", mode := .inBorrow, sizeBytes := 64, mutated := true }],
          callSites := [], slices := []
        }]
      } },
    { name := "neg_v3_borrow_slice_inout_in_alias", expectPass := false,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_rw.fmx",
        functions := [{
          name := "f", flattenAnnotated := false,
          params := [],
          callSites := [{
            callee := "mix",
            args := [⟨0, .param .inoutBorrow⟩, ⟨0, .param .inBorrow⟩]
          }],
          slices := []
        }]
      } },
    { name := "neg_v3_borrow_slice_inout_inout_alias", expectPass := false,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_ww.fmx",
        functions := [{
          name := "f", flattenAnnotated := false,
          params := [],
          callSites := [{
            callee := "swap",
            args := [⟨2, .param .inoutBorrow⟩, ⟨2, .param .inoutBorrow⟩]
          }],
          slices := []
        }]
      } },
    { name := "neg_v3_borrow_slice_escaping_slice", expectPass := false,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_esc_slice.fmx",
        functions := [{
          name := "f", flattenAnnotated := false,
          params := [], callSites := [],
          slices := [{ name := "view", root := 0, kind := .readSlice, escapesScope := true }]
        }]
      } },
    { name := "neg_v3_borrow_slice_flatten_large_byval", expectPass := false,
      payload := .v3BorrowSlice {
        source := "self_test_borrow_flatten_big.fmx",
        functions := [{
          name := "hot_big", flattenAnnotated := true,
          params := [{ name := "buf", mode := .byVal, sizeBytes := 128, mutated := false }],
          callSites := [], slices := []
        }]
      } },
    -- v3 Source Cross-Check Positive case: dynamic sub-slices wire[17..ct_end] & pkt[q_next..pkt.len]
    { name := "pos_v3_crosscheck_dynamic_subslice_clean", expectPass := true,
      payload := .v3SourceCrossCheck
        ("// fmx_idx_check inside comment is ignored\n" ++
         "@flatten\n" ++
         "fn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n" ++
         "    let note = \"fermix_trap inside string\";\n" ++
         "    if 17 <= ct_end && ct_end <= wire.len {\n" ++
         "        let ct = wire[17..ct_end];\n" ++
         "        return ct.len;\n" ++
         "    }\n" ++
         "    return 0;\n" ++
         "}\n" ++
         "@flatten\n" ++
         "fn parse_dns_tail(in pkt: Slice<u8>, q_next: usize) -> i64 {\n" ++
         "    if q_next <= pkt.len {\n" ++
         "        let tail = pkt[q_next..pkt.len];\n" ++
         "        return tail.len;\n" ++
         "    }\n" ++
         "    return -1;\n" ++
         "}\n")
        ("/* fmx_idx_check abort (*fp)() inside C comment */\n" ++
         "#include <stdint.h>\n#include <string.h>\n" ++
         "int64_t parse_wire(const uint8_t * restrict wire, uint8_t * restrict out, size_t ct_end, size_t wire_len) {\n" ++
         "    const char *s = \"fmx_idx_check fermix_trap\";\n" ++
         "    if (17 <= ct_end && ct_end <= wire_len) {\n" ++
         "        size_t n = ct_end - 17;\n" ++
         "        memcpy(out, wire + 17, n);\n" ++
         "        return (int64_t)n;\n" ++
         "    }\n" ++
         "    return 0;\n" ++
         "}\n" ++
         "int64_t parse_dns_tail(const uint8_t * restrict pkt, size_t q_next, size_t pkt_len) {\n" ++
         "    if (q_next <= pkt_len) {\n" ++
         "        return (int64_t)(pkt_len - q_next);\n" ++
         "    }\n" ++
         "    return -1;\n" ++
         "}\n")
        { source := "self_test_subslice_ok.fmx",
          functions := [
            { name := "parse_wire", flattenAnnotated := true,
              paramModes := some [.inBorrow, .inoutBorrow, .byVal],
              expectedGuardCount := some 1, expectedDeferCount := some 0, expectedReturnCount := some 2 },
            { name := "parse_dns_tail", flattenAnnotated := true,
              paramModes := some [.inBorrow, .byVal],
              expectedGuardCount := some 1, expectedDeferCount := some 0, expectedReturnCount := some 2 }
          ] } },
    -- v3 Source Cross-Check Negative 1: clean JSON + tampered .c containing fmx_idx_check
    { name := "neg_v3_crosscheck_tampered_c_idx_check", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n  if 17 <= ct_end { return 1; }\n  return 0;\n}\n"
        "int64_t parse_wire(const uint8_t *wire, uint8_t *out, size_t ct_end, size_t len) {\n  if (17 <= ct_end) { size_t i = fmx_idx_check(17, len); return (int64_t)i; }\n  return 0;\n}\n"
        { source := "self_test_tampered_c.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .inoutBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 2: clean JSON + #define evasion in .c
    { name := "neg_v3_crosscheck_c_define_evasion", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n  if 17 <= ct_end { return 1; }\n  return 0;\n}\n"
        "#define fmx_idx_check(i, n) (i)\nint64_t parse_wire(const uint8_t *wire, uint8_t *out, size_t ct_end) {\n  if (17 <= ct_end) { return 1; }\n  return 0;\n}\n"
        { source := "self_test_define_evasion.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .inoutBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 3: clean JSON + indirect (*fp)() call in .c
    { name := "neg_v3_crosscheck_c_indirect_fp_call", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n  if 17 <= ct_end { return 1; }\n  return 0;\n}\n"
        "int64_t parse_wire(const uint8_t *wire, uint8_t *out, size_t ct_end) {\n  if (17 <= ct_end) { return (*fp)(ct_end); }\n  return 0;\n}\n"
        { source := "self_test_indirect_fp.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .inoutBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 4: clean JSON + omitted @flatten function in .fmx
    { name := "neg_v3_crosscheck_omitted_flatten_fn", expectPass := false,
      payload := .v3SourceCrossCheck
        ("@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n" ++
         "@flatten\nfn hidden_hot(in pkt: Slice<u8>, q_next: usize) -> i64 { return 0; }\n")
        "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n"
        { source := "self_test_omitted_fn.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 5: clean JSON + inout downgraded to in in witness
    { name := "neg_v3_crosscheck_downgraded_inout_to_in", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, inout out: Slice<u8>, ct_end: usize) -> i64 {\n  if 17 <= ct_end { return 1; }\n  return 0;\n}\n"
        "int64_t parse_wire(const uint8_t *wire, uint8_t *out, size_t ct_end) {\n  if (17 <= ct_end) { return 1; }\n  return 0;\n}\n"
        { source := "self_test_downgraded_inout.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 6: clean JSON + inline asm / goto in .c
    { name := "neg_v3_crosscheck_c_inline_asm_or_goto", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { __asm__(\"nop\"); return 1; } return 0; }\n"
        { source := "self_test_inline_asm.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 7: clean JSON + C silently drops .fmx guard skeleton
    { name := "neg_v3_crosscheck_dropped_c_guard_skeleton", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { return 1; }\n"
        { source := "self_test_dropped_guard.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Positive 2: exact emit_c23.fmx FMX_LINK_NAME(sym) preamble macro
    { name := "pos_v3_crosscheck_fmx_link_name_preamble", expectPass := true,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#include <stdint.h>\n" ++
         "#include <stddef.h>\n" ++
         "#define FMX_LINK_NAME(sym) __asm__(sym)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_link_name_preamble.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedDeferCount := some 0, expectedReturnCount := some 2 }] } },
    -- v3 Source Cross-Check Negative 8: non-whitelisted #define aliasing __asm__
    { name := "neg_v3_crosscheck_evil_asm_define", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define EVIL_ASM(sym) __asm__(sym)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_evil_asm_define.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 9: FMX_LINK_NAME with extra RHS payload tokens
    { name := "neg_v3_crosscheck_fmx_link_name_extra_payload", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define FMX_LINK_NAME(sym) __asm__(sym) + 1\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_link_name_payload.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Positive 3: exact emit_expr.fmx hosted FMX_TRAP preamble macros
    { name := "pos_v3_crosscheck_fmx_trap_hosted_preamble", expectPass := true,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define FMX_TRAP(code) do { fprintf(stderr, \"FERMIX TRAP: code %d\\n\", (int)(code)); fflush(stderr); abort(); } while (0)\n" ++
         "#define FMX_TRAP_MSG(code, msg) do { (void)(code); fprintf(stderr, \"%s\\n\", (msg)); fflush(stderr); abort(); } while (0)\n" ++
         "#define FMX_UNREACHABLE() FMX_TRAP(FMX_TRAP_UNREACHABLE)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_trap_hosted_preamble.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedDeferCount := some 0, expectedReturnCount := some 2 }] } },
    -- v3 Source Cross-Check Positive 4: exact emit_expr.fmx freestanding FMX_TRAP preamble macros
    { name := "pos_v3_crosscheck_fmx_trap_freestanding_preamble", expectPass := true,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define FMX_TRAP(code) do { fermix_trap((uint32_t)(code)); for (;;) {} } while (0)\n" ++
         "#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_trap_freestanding_preamble.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedDeferCount := some 0, expectedReturnCount := some 2 }] } },
    -- v3 Source Cross-Check Negative 10: FMX_TRAP invoked inside @flatten body
    { name := "neg_v3_crosscheck_fmx_trap_in_flatten_body", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define FMX_TRAP(code) do { fermix_trap((uint32_t)(code)); for (;;) {} } while (0)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { FMX_TRAP(1); return 1; } return 0; }\n")
        { source := "self_test_trap_in_body.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Negative 11: non-whitelisted macro aliasing FMX_TRAP
    { name := "neg_v3_crosscheck_evil_trap_define", expectPass := false,
      payload := .v3SourceCrossCheck
        "@flatten\nfn parse_wire(in wire: Slice<u8>, ct_end: usize) -> i64 { if 17 <= ct_end { return 1; } return 0; }\n"
        ("#define EVIL_TRAP(c) FMX_TRAP(c)\n" ++
         "int64_t parse_wire(const uint8_t *wire, size_t ct_end) { if (17 <= ct_end) { return 1; } return 0; }\n")
        { source := "self_test_evil_trap_define.fmx",
          functions := [{
            name := "parse_wire", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal] }] } },
    -- v3 Source Cross-Check Positive 5 (fermix-formal#26 U3): early-exit lower-bound guard on pkt.data[total_len - 1]
    { name := "pos_v3_crosscheck_unsigned_sub_early_exit_guarded", expectPass := true,
      payload := .v3SourceCrossCheck
        ("@flatten\n" ++
         "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n" ++
         "    if total_len < 1 || total_len > pkt.length || total_len > 64 {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt.data[total_len - 1];\n" ++
         "}\n")
        ("uint8_t parse_pkt(const Packet * restrict pkt, size_t total_len) {\n" ++
         "    if (total_len < 1 || total_len > pkt->length || total_len > 64) {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt->data[total_len - 1];\n" ++
         "}\n")
        { source := "self_test_bug8_guarded.fmx",
          functions := [{
            name := "parse_pkt", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedReturnCount := some 2,
            topIntervalCount := some 0 }] } },
    -- v3 Source Cross-Check Positive 6 (fermix-formal#26 U3): positive branch & constant lower-bound guards
    { name := "pos_v3_crosscheck_unsigned_sub_branch_and_const_guarded", expectPass := true,
      payload := .v3SourceCrossCheck
        ("@flatten\n" ++
         "fn parse_branch(in pkt: Packet, total_len: usize) -> u8 {\n" ++
         "    let k: usize = 4;\n" ++
         "    if total_len >= 1 && total_len <= 64 {\n" ++
         "        return pkt.data[total_len - 1] + pkt.data[k - 1];\n" ++
         "    }\n" ++
         "    return 0;\n" ++
         "}\n")
        ("uint8_t parse_branch(const Packet * restrict pkt, size_t total_len) {\n" ++
         "    size_t k = 4;\n" ++
         "    if (total_len >= 1 && total_len <= 64) {\n" ++
         "        return pkt->data[total_len - 1] + pkt->data[k - 1];\n" ++
         "    }\n" ++
         "    return 0;\n" ++
         "}\n")
        { source := "self_test_bug8_branch_const.fmx",
          functions := [{
            name := "parse_branch", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedReturnCount := some 2,
            topIntervalCount := some 0 }] } },
    -- v3 Source Cross-Check Negative 12 (fermix-formal#26 U3 Bug #8): missing total_len >= 1 guard -> REJECT
    { name := "neg_v3_crosscheck_unsigned_sub_missing_lower_bound", expectPass := false,
      payload := .v3SourceCrossCheck
        ("@flatten\n" ++
         "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n" ++
         "    if total_len > pkt.length || total_len > 64 {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt.data[total_len - 1];\n" ++
         "}\n")
        ("uint8_t parse_pkt(const Packet * restrict pkt, size_t total_len) {\n" ++
         "    if (total_len > pkt->length || total_len > 64) {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt->data[total_len - 1];\n" ++
         "}\n")
        { source := "self_test_bug8_unguarded.fmx",
          functions := [{
            name := "parse_pkt", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedReturnCount := some 2,
            topIntervalCount := some 0 }] } },
    -- v3 Source Cross-Check Negative 13 (fermix-formal#26 U3): insufficient lower bound (total_len < 1 on total_len - 2) -> REJECT
    { name := "neg_v3_crosscheck_unsigned_sub_insufficient_lower_bound", expectPass := false,
      payload := .v3SourceCrossCheck
        ("@flatten\n" ++
         "fn parse_pkt(in pkt: Packet, total_len: usize) -> u8 {\n" ++
         "    if total_len < 1 || total_len > 64 {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt.data[total_len - 2];\n" ++
         "}\n")
        ("uint8_t parse_pkt(const Packet * restrict pkt, size_t total_len) {\n" ++
         "    if (total_len < 1 || total_len > 64) {\n" ++
         "        return 0;\n" ++
         "    }\n" ++
         "    return pkt->data[total_len - 2];\n" ++
         "}\n")
        { source := "self_test_bug8_insufficient.fmx",
          functions := [{
            name := "parse_pkt", flattenAnnotated := true,
            paramModes := some [.inBorrow, .byVal],
            expectedGuardCount := some 1, expectedReturnCount := some 2,
            topIntervalCount := some 0 }] } }
  ]

def runSelfTest : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  let mut posCount := 0
  let mut negCount := 0
  for tc in selfTestCases do
    let isPass := tc.runIsOk
    if tc.expectPass then
      posCount := posCount + 1
    else
      negCount := negCount + 1
    if isPass == tc.expectPass then
      passed := passed + 1
      let label := if tc.expectPass then "PASS (accepted)" else "PASS (caught bug)"
      IO.println s!"[OK]   {tc.name}: {label}"
    else
      failed := failed + 1
      let label := if tc.expectPass then "UNEXPECTED FAIL" else "UNEXPECTED PASS (missed bug!)"
      IO.eprintln s!"[FAIL] {tc.name}: {label}"
  IO.println s!"fmx-tv --self-test: {passed}/{selfTestCases.length} passed ({posCount} positive, {negCount} negative)"
  if failed == 0 then pure 0 else pure 1

/-! ## 6. Witness File Checking (`--check <witness.json>`, `--source <file.fmx> --c-out <file.c>`) -/

def runCheck (path : String) : IO UInt32 := do
  let content ←
    try
      IO.FS.readFile path
    catch e =>
      IO.eprintln s!"fmx-tv error: failed to read '{path}': {e}"
      return 2
  match decodeWitness content with
  | .error msg =>
      IO.eprintln s!"fmx-tv error: invalid witness '{path}': {msg}"
      return 2
  | .ok (.v1 name surface lowered) =>
      let res := validateWitness surface lowered
      let expected := evalSurfProgram surface
      let verdictJson := encodeVerdict name res expected
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .mismatch _ _ => pure 1
  | .ok (.v2Drop name surface lowered) =>
      let res := validateDropWitness surface lowered
      let expected := evalDropSurfProgram surface
      let verdictJson := encodeDropVerdict name res expected
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .mismatch _ _ => pure 1
  | .ok (.v2Bce name surface lowered) =>
      let res := validateBceWitness surface lowered
      let expected := evalBceSurf surface
      let verdictJson := encodeBceVerdict name res expected
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .mismatch _ _ => pure 1
  | .ok (.v2CursorBce name guard accesses) =>
      let res := validateCursorBceWitness guard accesses
      let verdictJson := encodeCursorBceVerdict name guard accesses.length res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3Cfg w) =>
      let res := validateCfgWitness w
      let verdictJson := encodeCfgVerdict w res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3CoreIr w) =>
      let res := validateCoreIrWitness w
      let verdictJson := encodeCoreIrVerdict w res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3C23 w) =>
      let res := validateC23Witness w
      let verdictJson := encodeC23Verdict w res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3FlattenAudit w) =>
      let res := validateFlattenWitness w
      let verdictJson := encodeFlattenVerdict w res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3BorrowSlice w) =>
      let res := FermixFormal.BorrowSlice.validateBorrowSliceWitness w
      let verdictJson := encodeBorrowSliceVerdict w res
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .invalid _ => pure 1
  | .ok (.v3SourceCrossCheck _) =>
      IO.eprintln s!"fmx-tv error: kind 'source-cross-check' requires --source <file.fmx> --c-out <file.c>"
      return 2

def decodePreambleTok (j : Json) : Except String FermixFormal.SourceCrossCheck.Tok := do
  let arr ← j.getArr?
  match arr.toList with
  | [kindJson, valJson] =>
      let kind ← kindJson.getStr?
      let val ← valJson.getStr?
      match kind with
      | "ident" => pure (.ident val)
      | "num" => pure (.num val)
      | "sym" =>
          match val.toList with
          | [c] => pure (.sym c)
          | _ => throw s!"preamble manifest 'sym' token must be a single character, got '{val}'"
      | other => throw s!"unsupported preamble manifest token kind '{other}'"
  | [kindJson] =>
      let kind ← kindJson.getStr?
      match kind with
      | "strLit" => pure .strLit
      | "charLit" => pure .charLit
      | "newline" => pure .newline
      | other => throw s!"unsupported unary preamble manifest token kind '{other}'"
  | _ => throw "preamble manifest token must be a 1- or 2-element array"

def decodePreambleAbiManifest (text : String) :
    Except String FermixFormal.SourceCrossCheck.PreambleAbiManifest := do
  let root ← Json.parse text
  let schema ← getStrField root "schema"
  let version ← (← getField root "version").getNat?
  let compilerAbi ← getStrField root "compilerAbi"
  let checksum ← getStrField root "checksum"
  let macrosArr ← (← getField root "macros").getArr?
  let mut macros : List FermixFormal.SourceCrossCheck.PreambleMacroEntry := []
  for item in macrosArr do
    let name ← getStrField item "name"
    let rhsArr ← (← getField item "rhs").getArr?
    let mut rhs : List FermixFormal.SourceCrossCheck.Tok := []
    for tokJson in rhsArr do
      rhs := rhs ++ [← decodePreambleTok tokJson]
    macros := macros ++ [({ name := name, rhs := rhs } : FermixFormal.SourceCrossCheck.PreambleMacroEntry)]
  pure { schema, version, compilerAbi, checksum, macros }

def runCrossCheck (witnessPath sourcePath cOutPath : String)
    (manifestPath : Option String := none) : IO UInt32 := do
  let witnessContent ←
    try
      IO.FS.readFile witnessPath
    catch e =>
      IO.eprintln s!"fmx-tv error: failed to read witness '{witnessPath}': {e}"
      return 2
  let fmxContent ←
    try
      IO.FS.readFile sourcePath
    catch e =>
      IO.eprintln s!"fmx-tv error: failed to read source '{sourcePath}': {e}"
      return 2
  let cContent ←
    try
      IO.FS.readFile cOutPath
    catch e =>
      IO.eprintln s!"fmx-tv error: failed to read C output '{cOutPath}': {e}"
      return 2
  let manifestOpt ←
    match manifestPath with
    | none => pure none
    | some mp =>
        let mText ←
          try
            IO.FS.readFile mp
          catch e =>
            IO.eprintln s!"fmx-tv error: failed to read preamble manifest '{mp}': {e}"
            return 2
        match decodePreambleAbiManifest mText with
        | .ok m => pure (some m)
        | .error msg =>
            IO.eprintln s!"fmx-tv error: invalid preamble manifest '{mp}': {msg}"
            return 2
  -- 1. Validate the JSON witness itself first (for flatten-audit / borrow-slice / source-cross-check).
  let root ←
    match Json.parse witnessContent with
    | .ok j => pure j
    | .error msg =>
        IO.eprintln s!"fmx-tv error: invalid JSON in '{witnessPath}': {msg}"
        return 2
  match decodeWitness witnessContent with
  | .error msg =>
      IO.eprintln s!"fmx-tv error: invalid witness '{witnessPath}': {msg}"
      return 2
  | .ok (.v3FlattenAudit w) =>
      match validateFlattenWitness w with
      | .invalid f =>
          IO.println (encodeFlattenVerdict w (.invalid f)).pretty
          return 1
      | .ok => pure ()
  | .ok (.v3BorrowSlice w) =>
      match FermixFormal.BorrowSlice.validateBorrowSliceWitness w with
      | .invalid f =>
          IO.println (encodeBorrowSliceVerdict w (.invalid f)).pretty
          return 1
      | .ok => pure ()
  | .ok (.v3SourceCrossCheck _) => pure ()
  | .ok _ =>
      IO.eprintln s!"fmx-tv error: --source/--c-out cross-checking requires a fmx-tv-v3 witness with 'functions'"
      return 2
  -- 2. Extract CrossCheckWitness and run independent .fmx/.c cross-checker.
  let ccWitness ←
    match decodeCrossCheckWitness root with
    | .ok w => pure w
    | .error msg =>
        IO.eprintln s!"fmx-tv error: failed to decode cross-check witness '{witnessPath}': {msg}"
        return 2
  let ccRes :=
    match manifestOpt with
    | some m => FermixFormal.SourceCrossCheck.crossCheckSourceAndCWithManifest m fmxContent cContent ccWitness
    | none => FermixFormal.SourceCrossCheck.crossCheckSourceAndC fmxContent cContent ccWitness
  let verdictJson := encodeCrossCheckVerdict ccWitness sourcePath cOutPath ccRes
  IO.println verdictJson.pretty
  match ccRes with
  | .ok => pure 0
  | .invalid _ => pure 1


/-! ## 6. ABI Classifier JSON Test-Vector Exporter (`--emit-abi-vectors`, `fermix#631`) -/

private def encodeTargetAbi : FermixFormal.AbiClassifier.TargetAbi → String
  | .sysvAmd64 => "sysv_amd64"
  | .win64Msvc => "win64_msvc"

private def encodeLinkageKind : FermixFormal.AbiClassifier.LinkageKind → String
  | .externC => "extern_c"
  | .internalStatic => "internal_static"

private def encodeGprReg : FermixFormal.AbiClassifier.GprReg → String
  | .rax => "rax"
  | .rdi => "rdi"
  | .rsi => "rsi"
  | .rdx => "rdx"
  | .rcx => "rcx"
  | .r8  => "r8"
  | .r9  => "r9"

private def encodeXmmReg : FermixFormal.AbiClassifier.XmmReg → String
  | .xmm0 => "xmm0"
  | .xmm1 => "xmm1"
  | .xmm2 => "xmm2"
  | .xmm3 => "xmm3"
  | .xmm4 => "xmm4"
  | .xmm5 => "xmm5"
  | .xmm6 => "xmm6"
  | .xmm7 => "xmm7"

private def encodeRegSlot : FermixFormal.AbiClassifier.RegSlot → String
  | .gpr g => encodeGprReg g
  | .xmm x => encodeXmmReg x

private def encodeRetPassing : FermixFormal.AbiClassifier.RetPassing → Json
  | .retVoid => Json.mkObj [("mode", Json.str "void")]
  | .retInReg r => Json.mkObj [("mode", Json.str "reg"), ("reg", Json.str (encodeRegSlot r))]
  | .retInTwoRegs r0 r1 =>
      Json.mkObj [
        ("mode", Json.str "two_regs"),
        ("reg0", Json.str (encodeRegSlot r0)),
        ("reg1", Json.str (encodeRegSlot r1))
      ]
  | .retSret g =>
      Json.mkObj [("mode", Json.str "sret"), ("reg", Json.str (encodeGprReg g))]

private def encodeArgPassing : FermixFormal.AbiClassifier.ArgPassing → Json
  | .inReg r => Json.mkObj [("mode", Json.str "reg"), ("reg", Json.str (encodeRegSlot r))]
  | .inTwoRegs r0 r1 =>
      Json.mkObj [
        ("mode", Json.str "two_regs"),
        ("reg0", Json.str (encodeRegSlot r0)),
        ("reg1", Json.str (encodeRegSlot r1))
      ]
  | .byValStack off sz =>
      Json.mkObj [
        ("mode", Json.str "by_val_stack"),
        ("offset", Json.num off),
        ("size", Json.num sz)
      ]
  | .byPtrInReg g =>
      Json.mkObj [("mode", Json.str "by_ptr_reg"), ("reg", Json.str (encodeGprReg g))]
  | .byPtrOnStack off =>
      Json.mkObj [("mode", Json.str "by_ptr_stack"), ("offset", Json.num off)]
  | .inRegAndMirrorGpr x g =>
      Json.mkObj [
        ("mode", Json.str "reg_and_mirror_gpr"),
        ("xmm", Json.str (encodeXmmReg x)),
        ("gpr", Json.str (encodeGprReg g))
      ]

private def encodeCallPlan (name : String) (plan : FermixFormal.AbiClassifier.CallPlan) : Json :=
  let alJson : Json :=
    match plan.sysvAlSseCount with
    | some k => Json.num k
    | none => Json.null
  Json.mkObj [
    ("name", Json.str name),
    ("target", Json.str (encodeTargetAbi plan.target)),
    ("linkage", Json.str (encodeLinkageKind plan.linkage)),
    ("is_variadic", Json.bool plan.isVariadic),
    ("ret", encodeRetPassing plan.ret),
    ("args", Json.arr (plan.args.map encodeArgPassing).toArray),
    ("shadow_space_bytes", Json.num plan.shadowSpaceBytes),
    ("out_stack_bytes", Json.num plan.outStackBytes),
    ("call_site_frame_bytes", Json.num (FermixFormal.AbiClassifier.callSiteFrameBytes plan)),
    ("sysv_al_sse_count", alJson),
    ("win64_needs_unwind_info", Json.bool plan.win64NeedsUnwindInfo)
  ]

def buildAbiVectorsJson : Json :=
  let openAbi := FermixFormal.AbiClassifier.classifyCall
  let tyI64 : FermixFormal.AbiClassifier.TypeLayout := .intScalar 8
  let tyI32 : FermixFormal.AbiClassifier.TypeLayout := .intScalar 4
  let tyF64 : FermixFormal.AbiClassifier.TypeLayout := .floatScalar 8
  let tyPair := FermixFormal.AbiClassifier.tyPairVal
  let tyWide := FermixFormal.AbiClassifier.tyWideTriple
  let tyClosure := FermixFormal.AbiClassifier.tyFmxClosure
  let tyBitSet := FermixFormal.AbiClassifier.tyBitSetU32
  let tyMixIntFloat : FermixFormal.AbiClassifier.TypeLayout := .structAgg 16 8 .integer .sse
  let tySlice : FermixFormal.AbiClassifier.TypeLayout := .sliceAgg
  let tyArr8 : FermixFormal.AbiClassifier.TypeLayout := .arrayAgg 8 4
  let tyArr24 : FermixFormal.AbiClassifier.TypeLayout := .arrayAgg 24 8
  let vectors : List Json := [
    encodeCallPlan "sysv_extern_c_sum24"
      (openAbi .sysvAmd64 .externC false tyI64 [tyWide]),
    encodeCallPlan "sysv_internal_c_sum24"
      (openAbi .sysvAmd64 .internalStatic false tyI64 [tyWide]),
    encodeCallPlan "sysv_extern_c_mk24"
      (openAbi .sysvAmd64 .externC false tyWide [tyI64, tyI64, tyI64]),
    encodeCallPlan "win64_extern_c_sum24"
      (openAbi .win64Msvc .externC false tyI64 [tyWide]),
    encodeCallPlan "win64_extern_c_mk24"
      (openAbi .win64Msvc .externC false tyWide [tyI64, tyI64, tyI64]),
    encodeCallPlan "sysv_extern_pairVal_id"
      (openAbi .sysvAmd64 .externC false tyPair [tyPair]),
    encodeCallPlan "win64_extern_pairVal_id"
      (openAbi .win64Msvc .externC false tyPair [tyPair]),
    encodeCallPlan "sysv_extern_closure_apply"
      (openAbi .sysvAmd64 .externC false tyI64 [tyClosure, tyI64]),
    encodeCallPlan "win64_extern_closure_apply"
      (openAbi .win64Msvc .externC false tyI64 [tyClosure, tyI64]),
    encodeCallPlan "sysv_extern_bitset_u32"
      (openAbi .sysvAmd64 .externC false tyBitSet [tyBitSet]),
    encodeCallPlan "win64_extern_bitset_u32"
      (openAbi .win64Msvc .externC false tyBitSet [tyBitSet]),
    encodeCallPlan "sysv_extern_slice_arg"
      (openAbi .sysvAmd64 .externC false tySlice [tySlice]),
    encodeCallPlan "win64_extern_slice_arg"
      (openAbi .win64Msvc .externC false tySlice [tySlice]),
    encodeCallPlan "sysv_extern_mix_int_float_16b"
      (openAbi .sysvAmd64 .externC false tyMixIntFloat [tyMixIntFloat]),
    encodeCallPlan "sysv_extern_variadic_printf_f64"
      (openAbi .sysvAmd64 .externC true tyI32 [tyI64, tyF64]),
    encodeCallPlan "win64_extern_variadic_printf_f64"
      (openAbi .win64Msvc .externC true tyI32 [tyI64, tyF64]),
    encodeCallPlan "sysv_extern_7_ints_stack_spill"
      (openAbi .sysvAmd64 .externC false tyI64 [tyI64, tyI64, tyI64, tyI64, tyI64, tyI64, tyI64]),
    encodeCallPlan "win64_extern_5_ints_stack_spill"
      (openAbi .win64Msvc .externC false tyI64 [tyI64, tyI64, tyI64, tyI64, tyI64]),
    encodeCallPlan "sysv_extern_array_8b_and_24b"
      (openAbi .sysvAmd64 .externC false tyArr8 [tyArr8, tyArr24]),
    encodeCallPlan "win64_extern_array_8b_and_24b"
      (openAbi .win64Msvc .externC false tyArr8 [tyArr8, tyArr24])
  ]
  Json.mkObj [
    ("schema", Json.str "fmx-abi-vectors-v1"),
    ("source_module", Json.str "FermixFormal.AbiClassifier"),
    ("vectors", Json.arr vectors.toArray)
  ]

def runEmitAbiVectors : IO UInt32 := do
  IO.println buildAbiVectorsJson.pretty
  pure 0

structure CliOptions where
  selfTest : Bool := false
  emitAbiVectors : Bool := false
  showHelp : Bool := false
  sourcePath : Option String := none
  cOutPath : Option String := none
  witnessPath : Option String := none
  preambleManifestPath : Option String := none

def parseCliArgs (opts : CliOptions) : List String → Except String CliOptions
  | [] => .ok opts
  | "--self-test" :: rest => parseCliArgs { opts with selfTest := true } rest
  | "--emit-abi-vectors" :: rest => parseCliArgs { opts with emitAbiVectors := true } rest
  | "--help" :: rest => parseCliArgs { opts with showHelp := true } rest
  | "-h" :: rest => parseCliArgs { opts with showHelp := true } rest
  | "--check" :: path :: rest => parseCliArgs { opts with witnessPath := some path } rest
  | "--source" :: path :: rest => parseCliArgs { opts with sourcePath := some path } rest
  | "--c-out" :: path :: rest => parseCliArgs { opts with cOutPath := some path } rest
  | "--preamble-manifest" :: path :: rest =>
      parseCliArgs { opts with preambleManifestPath := some path } rest
  | ["--check"] => .error "missing argument for --check"
  | ["--source"] => .error "missing argument for --source"
  | ["--c-out"] => .error "missing argument for --c-out"
  | ["--preamble-manifest"] => .error "missing argument for --preamble-manifest"
  | arg :: rest =>
      if arg.startsWith "-" then
        .error s!"unknown option '{arg}'"
      else if opts.witnessPath.isSome then
        .error s!"unexpected extra positional argument '{arg}'"
      else
        parseCliArgs { opts with witnessPath := some arg } rest

def printUsage : IO Unit := do
  IO.println "fmx-tv — Fermix Lean 4 Translation Validator (schemas: fmx-tv-v1, fmx-tv-v2, fmx-tv-v3)"
  IO.println ""
  IO.println "Usage:"
  IO.println "  lake exe fmx-tv --self-test                                         Run built-in positive & negative validation tests (v1 + v2 + v3 + cross-check)"
  IO.println "  lake exe fmx-tv --check <witness.json>                              Validate a fmx-tv-v1, fmx-tv-v2, or fmx-tv-v3 JSON witness file"
  IO.println "  lake exe fmx-tv <witness.json>                                      Validate a JSON witness file directly (backward-compatible)"
  IO.println "  lake exe fmx-tv --source <file.fmx> --c-out <file.c> [--preamble-manifest <manifest.json>] <witness.json>"
  IO.println "                                                                      Validate witness AND cross-check raw .fmx source and emitted .c"
  IO.println "  lake exe fmx-tv --emit-abi-vectors                                  Emit SSOT ABI 1.0 JSON test vectors (SysV AMD64 & Win64/MSVC)"
  IO.println "  lake exe fmx-tv --help                                              Show this help message"

end FermixFormal.TvCli

def main (args : List String) : IO UInt32 :=
  match FermixFormal.TvCli.parseCliArgs {} args with
  | .error msg => do
      IO.eprintln s!"fmx-tv error: {msg}"
      FermixFormal.TvCli.printUsage
      pure 2
  | .ok opts =>
      if opts.showHelp then do
        FermixFormal.TvCli.printUsage
        pure 0
      else if opts.selfTest then
        FermixFormal.TvCli.runSelfTest
      else if opts.emitAbiVectors then
        FermixFormal.TvCli.runEmitAbiVectors
      else
        match opts.witnessPath, opts.sourcePath, opts.cOutPath with
        | some wPath, none, none =>
            FermixFormal.TvCli.runCheck wPath
        | some wPath, some sPath, some cPath =>
            FermixFormal.TvCli.runCrossCheck wPath sPath cPath opts.preambleManifestPath
        | some _, some _, none => do
            IO.eprintln "fmx-tv error: --source requires --c-out <file.c>"
            FermixFormal.TvCli.printUsage
            pure 2
        | some _, none, some _ => do
            IO.eprintln "fmx-tv error: --c-out requires --source <file.fmx>"
            FermixFormal.TvCli.printUsage
            pure 2
        | none, _, _ => do
            FermixFormal.TvCli.printUsage
            pure 2
