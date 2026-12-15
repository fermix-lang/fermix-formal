import Lean.Data.Json
import FermixFormal.TranslationValidator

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

/-- Schema identifiers enforced by `fmx-tv --check`. -/
def schemaVersion : String := "fmx-tv-v1"
def schemaVersionV2 : String := "fmx-tv-v2"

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

inductive WitnessFile where
  | v1 (name : String) (surface : SurfStmt) (lowered : CoreStmt)
  | v2Drop (name : String) (surface : DropSurfStmt) (lowered : DropCoreStmt)
  | v2Bce (name : String) (surface : BceSurfStmt) (lowered : BceCoreStmt)
  | v2CursorBce (name : String) (guard : CursorGuardSpec) (accesses : List CursorAccessSpec)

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
  else
    throw s!"unsupported schema '{schema}' (expected '{schemaVersion}' or '{schemaVersionV2}')"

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

/-! ## 5. Built-in Self-Test Suite (`--self-test`) -/

inductive SelfTestPayload where
  | v1 (surface : SurfStmt) (lowered : CoreStmt)
  | v2Drop (surface : DropSurfStmt) (lowered : DropCoreStmt)
  | v2Bce (surface : BceSurfStmt) (lowered : BceCoreStmt)
  | v2CursorBce (guard : CursorGuardSpec) (accesses : List CursorAccessSpec)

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
        [ { op := .loadU64Le, offset := 0, width := 4, elided := true } ] }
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

/-! ## 6. Witness File Checking (`--check <witness.json>`) -/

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

def printUsage : IO Unit := do
  IO.println "fmx-tv — Fermix Lean 4 Translation Validator (schemas: fmx-tv-v1, fmx-tv-v2)"
  IO.println ""
  IO.println "Usage:"
  IO.println "  lake exe fmx-tv --self-test             Run built-in positive & negative validation tests (v1 + v2)"
  IO.println "  lake exe fmx-tv --check <witness.json>  Validate a fmx-tv-v1 or fmx-tv-v2 (drop/bce/cursor-bce) JSON witness file"
  IO.println "  lake exe fmx-tv --help                  Show this help message"

end FermixFormal.TvCli

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--self-test"] => FermixFormal.TvCli.runSelfTest
  | ["--check", path] => FermixFormal.TvCli.runCheck path
  | ["--help"] | ["-h"] => do
      FermixFormal.TvCli.printUsage
      pure 0
  | _ => do
      FermixFormal.TvCli.printUsage
      pure 2
