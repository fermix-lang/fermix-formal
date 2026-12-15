import Lean.Data.Json
import FermixFormal.TranslationValidator

/-!
# `fmx-tv` — Executable Lean 4 Translation Validator CLI (`fmx-tv-v1`)

Standalone executable wrapper around `FermixFormal.TranslationValidator.validateWitness`.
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
open FermixFormal.TranslationValidator

/-- Schema identifier enforced by `fmx-tv --check`. -/
def schemaVersion : String := "fmx-tv-v1"

/-! ## 1. JSON Decoding (`fmx-tv-v1`) -/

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

structure WitnessFile where
  name : String
  surface : SurfStmt
  lowered : CoreStmt

def decodeWitness (text : String) : Except String WitnessFile := do
  let root ← Json.parse text
  let schema ← getStrField root "schema"
  if schema != schemaVersion then
    throw s!"unsupported schema '{schema}' (expected '{schemaVersion}')"
  let name :=
    match root.getObjVal? "name" with
    | .ok v => (v.getStr?).toOption.getD "<unnamed>"
    | .error _ => "<unnamed>"
  let surfJson ← getField root "surface"
  let coreJson ← getField root "lowered"
  let surface ← decodeSurfStmt surfJson
  let lowered ← decodeCoreStmt coreJson
  pure { name, surface, lowered }

/-! ## 2. JSON Encoding for Outcomes, Traces, and Verdicts -/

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

/-! ## 3. Built-in Self-Test Suite (`--self-test`) -/

structure SelfTestCase where
  name : String
  expectPass : Bool
  surface : SurfStmt
  lowered : CoreStmt

def selfTestCases : List SelfTestCase :=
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
  [
    -- Positive cases: must PASS
    { name := "pos_inline_defer_print", expectPass := true,
      surface := inlineDeferSurf, lowered := lowerProgram inlineDeferSurf },
    { name := "pos_block_defer_print", expectPass := true,
      surface := blockDeferSurf, lowered := lowerProgram blockDeferSurf },
    { name := "pos_errdefer_on_err", expectPass := true,
      surface := errdeferErrSurf, lowered := lowerProgram errdeferErrSurf },
    { name := "pos_errdefer_on_ok", expectPass := true,
      surface := errdeferOkSurf, lowered := lowerProgram errdeferOkSurf },
    { name := "pos_nested_lifo_defer_errdefer_err", expectPass := true,
      surface := nestedLifoErrSurf, lowered := lowerProgram nestedLifoErrSurf },
    { name := "pos_nested_lifo_defer_errdefer_ok", expectPass := true,
      surface := nestedLifoOkSurf, lowered := lowerProgram nestedLifoOkSurf },
    { name := "pos_sink_reinit_with_defer", expectPass := true,
      surface := sinkReinitDeferSurf, lowered := lowerProgram sinkReinitDeferSurf },
    { name := "pos_if_defer_assert", expectPass := true,
      surface := ifDeferAssertSurf, lowered := lowerProgram ifDeferAssertSurf },
    -- Negative cases: must FAIL (validator must catch every lowering bug)
    { name := "neg_dropped_defer_print", expectPass := false,
      surface := inlineDeferSurf,
      lowered := .seq (.builtinPrint 1) (.retOk 0) },
    { name := "neg_swapped_lifo_order", expectPass := false,
      surface := twoDefersSurf,
      lowered := .seq (.builtinPrint 1) (.seq (.builtinPrint 2) (.retOk 0)) },
    { name := "neg_errdefer_fires_on_retOk", expectPass := false,
      surface := errdeferOkSurf,
      lowered := .seq (.builtinPrint 99) (.retOk 0) },
    { name := "neg_missing_sink_reinit", expectPass := false,
      surface := sinkReinitDeferSurf,
      lowered := .seq (.assign 0 10) (.seq (.builtinPrint 77) (.retOk 0)) },
    { name := "neg_wrong_return_outcome", expectPass := false,
      surface := errdeferErrSurf,
      lowered := .seq (.builtinPrint 99) (.retOk 7) }
  ]

def runSelfTest : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  let mut posCount := 0
  let mut negCount := 0
  for tc in selfTestCases do
    let res := validateWitness tc.surface tc.lowered
    let isPass := res.isOk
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

/-! ## 4. Witness File Checking (`--check <witness.json>`) -/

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
  | .ok w =>
      let res := validateWitness w.surface w.lowered
      let expected := evalSurfProgram w.surface
      let verdictJson := encodeVerdict w.name res expected
      IO.println verdictJson.pretty
      match res with
      | .ok => pure 0
      | .mismatch _ _ => pure 1

def printUsage : IO Unit := do
  IO.println "fmx-tv — Fermix Lean 4 Translation Validator (schema: fmx-tv-v1)"
  IO.println ""
  IO.println "Usage:"
  IO.println "  lake exe fmx-tv --self-test             Run built-in positive & negative validation tests"
  IO.println "  lake exe fmx-tv --check <witness.json>  Validate a fmx-tv-v1 JSON witness file"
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
