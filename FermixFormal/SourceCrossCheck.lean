import FermixFormal.BorrowSlice

/-!
# `FermixFormal.SourceCrossCheck` — Independent `.fmx`/`.c` Source Cross-Checker

Pure-kernel Lean 4 independent validator that kicks `emit_tv.fmx` out of the Trusted Computing
Base (TCB) by directly cross-checking raw `.fmx` source text, emitted `.c` source text, and
the `fmx-tv-v3` JSON witness together:

1. **Comment- & String-Stripping Token Lexer (`lexSource`, `Tok`)**:
   - Strips `// ...` line comments, `/* ... */` block comments, `"..."` string literals
     (respecting `\"`/`\\` escapes), and `'...'` char literals without merging adjacent tokens.
   - Preserves newline tokens for C preprocessor `#define` line boundaries while handling
     backslash line continuations (`\\\n`).
2. **`.fmx` Top-Level `@flatten` Signature Bijection (`checkFlattenBijection`,
   `flatten_set_bijection_sound`)**:
   - Extracts every top-level `@flatten`-annotated `fn` declaration (name, `in`/`inout`/`byVal`
     parameter modifiers, and guard/`defer`/`return` skeleton counts).
   - Enforces exact bidirectional set equality with the witness's `@flatten` function list
     (catching omitted `@flatten` functions, phantom witness entries, and downgraded
     `inout` → `in` parameter modifiers).
3. **`.c` Restricted C23 Sub-Lexer & Body Audit (`auditCDefines`, `auditCBody`,
   `c_body_trap_free_sound`)**:
   - Rejects `#define` macro redefinitions or aliasing of `fmx_idx_check`, `fermix_trap`,
     `abort`, `__builtin_trap`, `exit`, `_Exit`, `asm`, `goto`, or audited `@flatten` names
     (whitelisting ONLY the exact top-level `emit_c23.fmx` preamble macro
     `#define FMX_LINK_NAME(sym) __asm__(sym)`).
   - Rejects inline `asm`/`__asm`/`__asm__`, `goto`, indirect function pointer calls
     `(*...)(...)`, `fmx_idx_check`, `fermix_trap`, `abort`, `__builtin_trap`, and undeclared
     raw/FFI calls inside every audited `@flatten` C function body.
4. **Control-Flow Guard & `defer` Skeleton Alignment (`checkSkeletonAlignment`,
   `source_cross_check_sound`)**:
   - Verifies that control-flow guard counts (`if`/`while`/`for`/`match`), `defer`/`errdefer`
     counts, and return-path counts align between `.fmx`, `.c`, and the witness.

Zero external dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace FermixFormal.SourceCrossCheck

open FermixFormal.BorrowSlice

/-! ## 1. Comment- and String-Stripping Token Lexer -/

/-- Token produced by the comment- and string-stripping lexer for `.fmx` and `.c`. -/
inductive Tok where
  | ident (s : String)
  | num (s : String)
  | sym (c : Char)
  | strLit
  | charLit
  | newline
  deriving DecidableEq, Repr, BEq

def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- Skip characters until `\n` (leaving `\n` in the remaining list so line boundaries stay intact). -/
def skipLineComment : List Char → List Char
  | [] => []
  | '\n' :: rest => '\n' :: rest
  | _ :: rest => skipLineComment rest

/-- Skip characters inside `/* ... */` until the closing `*/`. -/
def skipBlockComment : List Char → List Char
  | [] => []
  | '*' :: '/' :: rest => rest
  | _ :: rest => skipBlockComment rest

/-- Skip characters inside a quoted string or char literal (handling `\` escapes). -/
def skipQuoted (quote : Char) : List Char → List Char
  | [] => []
  | '\\' :: _ :: rest => skipQuoted quote rest
  | c :: rest => if c == quote then rest else skipQuoted quote rest

/-- Collect contiguous identifier characters. -/
def takeIdentAux (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: rest =>
      if isIdentCont c then
        takeIdentAux (c :: acc) rest
      else
        (acc.reverse, c :: rest)

/-- Collect contiguous numeric literal characters. -/
def takeNumAux (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: rest =>
      if c.isAlphanum || c == '_' then
        takeNumAux (c :: acc) rest
      else
        (acc.reverse, c :: rest)

/-- Fuel-bounded total lexer stripping `//`, `/* ... */`, `"..."`, and `'...'`. -/
def lexLoop : Nat → List Char → List Tok → List Tok
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, '/' :: '/' :: rest, acc =>
      lexLoop fuel (skipLineComment rest) acc
  | fuel + 1, '/' :: '*' :: rest, acc =>
      lexLoop fuel (skipBlockComment rest) acc
  | fuel + 1, '"' :: rest, acc =>
      lexLoop fuel (skipQuoted '"' rest) (.strLit :: acc)
  | fuel + 1, '\'' :: rest, acc =>
      lexLoop fuel (skipQuoted '\'' rest) (.charLit :: acc)
  | fuel + 1, '\\' :: '\n' :: rest, acc =>
      lexLoop fuel rest acc
  | fuel + 1, '\\' :: '\r' :: '\n' :: rest, acc =>
      lexLoop fuel rest acc
  | fuel + 1, '\n' :: rest, acc =>
      lexLoop fuel rest (.newline :: acc)
  | fuel + 1, c :: rest, acc =>
      if c == ' ' || c == '\t' || c == '\r' then
        lexLoop fuel rest acc
      else if isIdentStart c then
        let (chars, rem) := takeIdentAux [c] rest
        lexLoop fuel rem (.ident (String.ofList chars) :: acc)
      else if c.isDigit then
        let (chars, rem) := takeNumAux [c] rest
        lexLoop fuel rem (.num (String.ofList chars) :: acc)
      else
        lexLoop fuel rest (.sym c :: acc)

/-- Lex raw `.fmx` or `.c` source text into tokens with comments and string contents stripped. -/
def lexSource (src : String) : List Tok :=
  let cs := src.toList
  lexLoop (cs.length + 1) cs []

/-- Remove `.newline` tokens for free-form syntax scanning. -/
def dropNewlines (toks : List Tok) : List Tok :=
  toks.filter (fun t => t != .newline)

/-! ## 2. Balanced Delimiter & Skeleton Counting Helpers -/

/-- Consume tokens inside a balanced delimiter pair (`openC` / `closeC`) after the opening
delimiter has already been consumed. Returns `(innerTokens, remainingTokensAfterClose)`. -/
def takeBalanced (openC closeC : Char) : Nat → Nat → List Tok → List Tok → List Tok × List Tok
  | 0, _, _, acc => (acc.reverse, [])
  | _, _, [], acc => (acc.reverse, [])
  | fuel + 1, depth, t :: rest, acc =>
      if t == .sym openC then
        takeBalanced openC closeC fuel (depth + 1) rest (t :: acc)
      else if t == .sym closeC then
        if depth == 0 then
          (acc.reverse, rest)
        else
          takeBalanced openC closeC fuel (depth - 1) rest (t :: acc)
      else
        takeBalanced openC closeC fuel depth rest (t :: acc)

/-- Split a parameter-list token stream by top-level `,` (respecting nested `()`, `<>`, `[]`, `{}`). -/
def splitTopLevelCommas : Nat → Nat → List Tok → List Tok → List (List Tok) → List (List Tok)
  | 0, _, _, cur, acc =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
  | _, _, [], cur, acc =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
  | fuel + 1, depth, t :: rest, cur, acc =>
      if t == .sym '(' || t == .sym '<' || t == .sym '[' || t == .sym '{' then
        splitTopLevelCommas fuel (depth + 1) rest (t :: cur) acc
      else if t == .sym ')' || t == .sym '>' || t == .sym ']' || t == .sym '}' then
        splitTopLevelCommas fuel (depth - 1) rest (t :: cur) acc
      else if t == .sym ',' && depth == 0 then
        splitTopLevelCommas fuel 0 rest [] (cur.reverse :: acc)
      else
        splitTopLevelCommas fuel depth rest (t :: cur) acc

/-- Extract the `ParamMode` of a single `.fmx` parameter token slice. -/
def parseFmxParamMode (paramToks : List Tok) : ParamMode :=
  match paramToks with
  | .ident "inout" :: _ => .inoutBorrow
  | .ident "in" :: _ => .inBorrow
  | _ =>
      if paramToks.any (fun t => t == .ident "inout") then .inoutBorrow
      else if paramToks.any (fun t => t == .ident "in") then .inBorrow
      else .byVal

/-- Parse all parameter modes from the tokens inside a `.fmx` `fn name(...)` parameter list. -/
def parseFmxParamModes (paramListToks : List Tok) : List ParamMode :=
  if paramListToks.isEmpty then []
  else
    let segments := splitTopLevelCommas (paramListToks.length + 1) 0 paramListToks [] []
    segments.filter (fun seg => !seg.isEmpty) |>.map parseFmxParamMode

/-- Count how many tokens in `toks` are identifiers belonging to `keywords`. -/
def countIdentsIn (keywords : List String) (toks : List Tok) : Nat :=
  toks.foldl (fun acc t =>
    match t with
    | .ident s => if keywords.contains s then acc + 1 else acc
    | _ => acc) 0

def fmxGuardKeywords : List String := ["if", "while", "for", "match"]
def fmxDeferKeywords : List String := ["defer", "errdefer"]
def cGuardKeywords : List String := ["if", "while", "for", "switch"]

/-! ## 3. `.fmx` Top-Level `@flatten` Signature Extractor -/

/-- Extracted top-level `.fmx` function signature and control-flow skeleton. -/
structure FmxFnSig where
  name : String
  flattenAnnotated : Bool
  paramModes : List ParamMode
  guardCount : Nat
  deferCount : Nat
  returnCount : Nat
  body : List Tok := []
  deriving DecidableEq, Repr, BEq

/-- Skip tokens between `fn name(...)` and its opening `{` (or `;` for an extern prototype). -/
def skipToBodyOrSemi : Nat → List Tok → Option (List Tok)
  | 0, _ => none
  | _, [] => none
  | _ + 1, .sym '{' :: rest => some rest
  | _, .sym ';' :: _ => none
  | fuel + 1, .sym '(' :: rest =>
      let (_, after) := takeBalanced '(' ')' (rest.length + 1) 0 rest []
      skipToBodyOrSemi fuel after
  | fuel + 1, _ :: rest => skipToBodyOrSemi fuel rest

/-- Scan top-level `.fmx` tokens (newlines stripped) to extract all `fn` declarations,
tracking whether each was preceded by `@flatten`. -/
def extractFmxFnsLoop : Nat → Bool → List Tok → List FmxFnSig → List FmxFnSig
  | 0, _, _, acc => acc.reverse
  | _, _, [], acc => acc.reverse
  | fuel + 1, pendingFlatten, .sym '@' :: .ident attr :: rest, acc =>
      let pf := pendingFlatten || (attr == "flatten")
      match rest with
      | .sym '(' :: rest2 =>
          let (_, after) := takeBalanced '(' ')' (rest2.length + 1) 0 rest2 []
          extractFmxFnsLoop fuel pf after acc
      | _ =>
          extractFmxFnsLoop fuel pf rest acc
  | fuel + 1, pendingFlatten, .ident "pub" :: rest, acc =>
      extractFmxFnsLoop fuel pendingFlatten rest acc
  | fuel + 1, pendingFlatten, .ident "export" :: rest, acc =>
      extractFmxFnsLoop fuel pendingFlatten rest acc
  | fuel + 1, pendingFlatten, .ident "inline" :: rest, acc =>
      extractFmxFnsLoop fuel pendingFlatten rest acc
  | fuel + 1, pendingFlatten, .ident "fn" :: .ident fnName :: rest, acc =>
      let restAfterGen :=
        match rest with
        | .sym '<' :: r => (takeBalanced '<' '>' (r.length + 1) 0 r []).2
        | .sym '[' :: r => (takeBalanced '[' ']' (r.length + 1) 0 r []).2
        | _ => rest
      match restAfterGen with
      | .sym '(' :: restParams =>
          let (paramToks, afterParams) := takeBalanced '(' ')' (restParams.length + 1) 0 restParams []
          match skipToBodyOrSemi (afterParams.length + 1) afterParams with
          | none =>
              extractFmxFnsLoop fuel false afterParams acc
          | some bodyStart =>
              let (bodyToks, afterBody) := takeBalanced '{' '}' (bodyStart.length + 1) 0 bodyStart []
              let sig : FmxFnSig := {
                name := fnName
                flattenAnnotated := pendingFlatten
                paramModes := parseFmxParamModes paramToks
                guardCount := countIdentsIn fmxGuardKeywords bodyToks
                deferCount := countIdentsIn fmxDeferKeywords bodyToks
                returnCount := countIdentsIn ["return"] bodyToks
                body := bodyToks
              }
              extractFmxFnsLoop fuel false afterBody (sig :: acc)
      | _ =>
          extractFmxFnsLoop fuel false restAfterGen acc
  | fuel + 1, _, .sym '{' :: rest, acc =>
      let (_, after) := takeBalanced '{' '}' (rest.length + 1) 0 rest []
      extractFmxFnsLoop fuel false after acc
  | fuel + 1, pendingFlatten, .ident kw :: rest, acc =>
      let pf :=
        if kw == "struct" || kw == "enum" || kw == "const" || kw == "let" || kw == "type" || kw == "extern" then
          false
        else
          pendingFlatten
      extractFmxFnsLoop fuel pf rest acc
  | fuel + 1, pendingFlatten, _ :: rest, acc =>
      extractFmxFnsLoop fuel pendingFlatten rest acc

/-- Extract all top-level `fn` definitions from a lexed `.fmx` token stream. -/
def extractFmxFns (toks : List Tok) : List FmxFnSig :=
  let clean := dropNewlines toks
  extractFmxFnsLoop (clean.length + 1) false clean []

/-- Extract only top-level `@flatten`-annotated `fn` definitions from a lexed `.fmx` token stream. -/
def extractFmxFlattenFns (toks : List Tok) : List FmxFnSig :=
  (extractFmxFns toks).filter (fun f => f.flattenAnnotated)

/-! ## 4. Witness Summary, Failure Diagnostics & `@flatten` Bijection -/

/-- Function-level summary extracted from an `fmx-tv-v3` JSON witness for source cross-checking. -/
structure WitnessFnSpec where
  name : String
  flattenAnnotated : Bool
  paramModes : Option (List ParamMode) := none
  expectedGuardCount : Option Nat := none
  expectedDeferCount : Option Nat := none
  expectedReturnCount : Option Nat := none
  topIntervalCount : Option Nat := none
  deriving DecidableEq, Repr, BEq

/-- Top-level witness summary fed into `crossCheckSourceAndC`. -/
structure CrossCheckWitness where
  source : String
  functions : List WitnessFnSpec
  allowedCallees : List String := []
  deriving DecidableEq, Repr, BEq

/-- Extract `@flatten`-annotated function entries from a `CrossCheckWitness`. -/
def witnessFlattenFns (w : CrossCheckWitness) : List WitnessFnSpec :=
  w.functions.filter (fun f => f.flattenAnnotated)

/-- Structured failure diagnostics emitted by `crossCheckSourceAndC`. -/
inductive CrossCheckFailure where
  | noFlattenFunctionsInWitness
  | omittedFlattenFnInWitness (fnName : String)
  | phantomFlattenFnInWitness (fnName : String)
  | paramModeMismatch (fnName : String) (fmxModes : List ParamMode) (witnessModes : List ParamMode)
  | forbiddenCDefine (macroName : String)
  | forbiddenCDefineAlias (macroName : String) (targetIdent : String)
  | missingCFunction (fnName : String)
  | forbiddenTrapInCBody (fnName : String) (ident : String)
  | forbiddenAsmInCBody (fnName : String) (ident : String)
  | forbiddenGotoInCBody (fnName : String)
  | indirectFnPtrCall (fnName : String)
  | undeclaredRawFfiCall (fnName : String) (callee : String)
  | guardSkeletonMismatch (fnName : String) (fmxGuards : Nat) (cGuards : Nat)
  | deferSkeletonMismatch (fnName : String) (fmxDefers : Nat) (expectedDefers : Nat)
  | returnSkeletonMismatch (fnName : String) (fmxReturns : Nat) (cReturns : Nat)
  | unguardedUnsignedSubIndex (fnName : String) (indexVar : String) (subConst : Nat)
  | preambleManifestBadSchema (schema : String)
  | preambleManifestBadVersion (version : Nat)
  | preambleManifestBadAbi (abi : String)
  | preambleManifestBadChecksum (declared : String) (computed : String)
  | preambleManifestEmpty
  | preambleManifestInvalidEntry (macroName : String)
  deriving DecidableEq, Repr, BEq

/-- Result of running the independent source cross-checker. -/
inductive CrossCheckResult where
  | ok
  | invalid (failure : CrossCheckFailure)
  deriving DecidableEq, Repr, BEq

def CrossCheckResult.isOk : CrossCheckResult → Bool
  | .ok => true
  | .invalid _ => false

/-- Check forward inclusion: every `.fmx` `@flatten` function appears in the witness
with matching parameter modifiers (whenever the witness specifies `paramModes`). -/
def checkFmxInWitness : List FmxFnSig → List WitnessFnSpec → CrossCheckResult
  | [], _ => .ok
  | f :: rest, witFns =>
      match witFns.find? (fun w => w.name == f.name) with
      | none => .invalid (.omittedFlattenFnInWitness f.name)
      | some w =>
          match w.paramModes with
          | none => checkFmxInWitness rest witFns
          | some modes =>
              if decide (f.paramModes = modes) then
                checkFmxInWitness rest witFns
              else
                .invalid (.paramModeMismatch f.name f.paramModes modes)

/-- Check reverse inclusion: every witness `@flatten` function appears in `.fmx`. -/
def checkWitnessInFmx : List WitnessFnSpec → List FmxFnSig → CrossCheckResult
  | [], _ => .ok
  | w :: rest, fmxFns =>
      match fmxFns.find? (fun f => f.name == w.name) with
      | none => .invalid (.phantomFlattenFnInWitness w.name)
      | some _ => checkWitnessInFmx rest fmxFns

/-- Exact bidirectional `@flatten` set equality + parameter modifier agreement check. -/
def checkFlattenBijection (fmxFns : List FmxFnSig) (witFns : List WitnessFnSpec) :
    CrossCheckResult :=
  match checkFmxInWitness fmxFns witFns with
  | .invalid f => .invalid f
  | .ok => checkWitnessInFmx witFns fmxFns

private theorem checkFmxInWitness_sound :
    ∀ (fmxFns : List FmxFnSig) (witFns : List WitnessFnSpec),
      checkFmxInWitness fmxFns witFns = .ok →
      ∀ f ∈ fmxFns, ∃ w ∈ witFns, w.name = f.name ∧
        (∀ modes, w.paramModes = some modes → f.paramModes = modes)
  | [], _, _, f, hf => by cases hf
  | hd :: tl, witFns, h, f, hf => by
      simp only [checkFmxInWitness] at h
      cases hFind : witFns.find? (fun w => w.name == hd.name) with
      | none => simp [hFind] at h
      | some w =>
          simp only [hFind] at h
          have hwMem : w ∈ witFns := List.mem_of_find?_eq_some hFind
          have hwName : w.name = hd.name := by
            have hp := List.find?_some hFind
            simpa [beq_iff_eq] using hp
          cases hModes : w.paramModes with
          | none =>
              simp only [hModes] at h
              cases hf with
              | head =>
                  exact ⟨w, hwMem, hwName, fun modes hEq => by simp [hModes] at hEq⟩
              | tail _ hmem =>
                  exact checkFmxInWitness_sound tl witFns h f hmem
          | some modes =>
              simp only [hModes] at h
              by_cases hEq : hd.paramModes = modes
              · simp only [hEq, decide_true, ↓reduceIte] at h
                cases hf with
                | head =>
                    refine ⟨w, hwMem, hwName, fun m hm => ?_⟩
                    have hmeq : modes = m := by simpa [hModes] using hm
                    subst hmeq
                    exact hEq
                | tail _ hmem =>
                    exact checkFmxInWitness_sound tl witFns h f hmem
              · simp [hEq] at h

private theorem checkWitnessInFmx_sound :
    ∀ (witFns : List WitnessFnSpec) (fmxFns : List FmxFnSig),
      checkWitnessInFmx witFns fmxFns = .ok →
      ∀ w ∈ witFns, ∃ f ∈ fmxFns, f.name = w.name
  | [], _, _, w, hw => by cases hw
  | hd :: tl, fmxFns, h, w, hw => by
      simp only [checkWitnessInFmx] at h
      cases hFind : fmxFns.find? (fun f => f.name == hd.name) with
      | none => simp [hFind] at h
      | some f =>
          simp only [hFind] at h
          cases hw with
          | head =>
              exact ⟨f, List.mem_of_find?_eq_some hFind, by
                have hp := List.find?_some hFind
                simpa [beq_iff_eq] using hp⟩
          | tail _ hmem =>
              exact checkWitnessInFmx_sound tl fmxFns h w hmem

/-- Soundness Theorem 1 (`flatten_set_bijection_sound`):
If `checkFlattenBijection fmxFns witFns = .ok`, then `.fmx` `@flatten` functions and witness
`@flatten` entries are in exact bidirectional name bijection, and every witness-specified
parameter modifier list (`in` / `inout` / `byVal`) matches `.fmx` verbatim. -/
theorem flatten_set_bijection_sound (fmxFns : List FmxFnSig) (witFns : List WitnessFnSpec)
    (h : checkFlattenBijection fmxFns witFns = .ok) :
    (∀ f ∈ fmxFns, ∃ w ∈ witFns, w.name = f.name ∧
      (∀ modes, w.paramModes = some modes → f.paramModes = modes)) ∧
    (∀ w ∈ witFns, ∃ f ∈ fmxFns, f.name = w.name) := by
  unfold checkFlattenBijection at h
  cases hFwd : checkFmxInWitness fmxFns witFns with
  | invalid err => simp [hFwd] at h
  | ok =>
      simp only [hFwd] at h
      exact ⟨checkFmxInWitness_sound fmxFns witFns hFwd,
             checkWitnessInFmx_sound witFns fmxFns h⟩

/-! ## 5. Restricted C23 Sub-Lexer, `#define` Hygiene Audit & Body Audit -/

/-- Trap/abort identifiers strictly prohibited inside audited `@flatten` C bodies. -/
def forbiddenTrapIdents : List String :=
  ["fmx_idx_check", "fermix_trap", "fermix_trap_code", "abort", "__builtin_trap",
   "FMX_TRAP", "FMX_TRAP_MSG"]

/-- Macro names that `#define` is strictly prohibited from redefining. -/
def forbiddenDefineNames : List String :=
  ["fmx_idx_check", "fermix_trap", "fermix_trap_code", "abort", "__builtin_trap",
   "exit", "_Exit"]

/-- Identifiers strictly prohibited on the right-hand side of any `#define` macro in emitted C. -/
def forbiddenDefineRhsIdents : List String :=
  ["fmx_idx_check", "fermix_trap", "fermix_trap_code", "abort", "__builtin_trap",
   "FMX_TRAP", "FMX_TRAP_MSG", "asm", "__asm", "__asm__", "goto"]

/-- Inline assembly keywords strictly prohibited inside audited `@flatten` C bodies. -/
def forbiddenAsmIdents : List String :=
  ["asm", "__asm", "__asm__", "FMX_MMIO_BARRIER"]

/-- Pure C23 builtin/primitive callees allowed inside audited `@flatten` C bodies. -/
def safeCBuiltinCallees : List String :=
  ["memcpy", "memmove", "memset", "sizeof", "alignof", "_Alignof", "typeof",
   "__builtin_expect", "__builtin_assume", "FMX_LIKELY", "FMX_UNLIKELY",
   "fmx_wrap_add_i8", "fmx_wrap_sub_i8", "fmx_wrap_mul_i8", "fmx_wrap_neg_i8",
   "fmx_wrap_add_i16", "fmx_wrap_sub_i16", "fmx_wrap_mul_i16", "fmx_wrap_neg_i16",
   "fmx_wrap_add_i32", "fmx_wrap_sub_i32", "fmx_wrap_mul_i32", "fmx_wrap_neg_i32",
   "fmx_wrap_add_i64", "fmx_wrap_sub_i64", "fmx_wrap_mul_i64", "fmx_wrap_neg_i64",
   "fmx_wrap_add_isize", "fmx_wrap_sub_isize", "fmx_wrap_mul_isize", "fmx_wrap_neg_isize",
   "fmx_wrap_add_u8", "fmx_wrap_sub_u8", "fmx_wrap_mul_u8",
   "fmx_wrap_add_u16", "fmx_wrap_sub_u16", "fmx_wrap_mul_u16",
   "fmx_wrap_add_u32", "fmx_wrap_sub_u32", "fmx_wrap_mul_u32",
   "fmx_wrap_add_u64", "fmx_wrap_sub_u64", "fmx_wrap_mul_u64"]

/-- C control-flow keywords that may precede `(` without representing a function call. -/
def cControlKeywords : List String :=
  ["if", "while", "for", "switch", "return", "sizeof", "alignof", "_Alignof", "typeof"]

/-- Split a token list into lines delimited by `.newline`. -/
def splitLinesAux (cur : List Tok) (acc : List (List Tok)) : List Tok → List (List Tok)
  | [] => (cur.reverse :: acc).reverse
  | .newline :: rest => splitLinesAux [] (cur.reverse :: acc) rest
  | t :: rest => splitLinesAux (t :: cur) acc rest

/-- Extract `(macroName, rhsTokens)` pairs from all `#define` preprocessor lines in C tokens. -/
def extractCDefines (toks : List Tok) : List (String × List Tok) :=
  let lines := splitLinesAux [] [] toks
  lines.filterMap (fun line =>
    match line with
    | .sym '#' :: .ident "define" :: .ident macroName :: rhs => some (macroName, rhs)
    | _ => none)

/-- Find the first forbidden identifier in a `#define` right-hand side token list. -/
def findForbiddenRhsIdent : List Tok → Option String
  | [] => none
  | .ident s :: rest =>
      if forbiddenDefineRhsIdents.contains s then some s else findForbiddenRhsIdent rest
  | _ :: rest => findForbiddenRhsIdent rest

/-- Exact token-level whitelist for the standard `emit_expr.fmx` top-level symbol-naming
preamble macro `#define FMX_LINK_NAME(sym) __asm__(sym)`. -/
def isWhitelistedLinkNameDefine (macroName : String) (rhs : List Tok) : Bool :=
  macroName == "FMX_LINK_NAME" &&
  rhs == [.sym '(', .ident "sym", .sym ')', .ident "__asm__", .sym '(', .ident "sym", .sym ')']

/-- Exact token-level whitelist for the standard `emit_expr.fmx` (`emit_portable_macros`)
hosted & freestanding trap/unreachable preamble macros. Note that `FMX_TRAP` and
`FMX_TRAP_MSG` remain in `forbiddenTrapIdents` so any invocation inside an audited
`@flatten` C function body is still strictly rejected by `auditCBody`. -/
def isWhitelistedTrapPreambleDefine (macroName : String) (rhs : List Tok) : Bool :=
  (macroName == "FMX_TRAP" &&
    (rhs == [.sym '(', .ident "code", .sym ')',
             .ident "do", .sym '{',
             .ident "fermix_trap", .sym '(', .sym '(', .ident "uint32_t", .sym ')',
             .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
             .ident "for", .sym '(', .sym ';', .sym ';', .sym ')', .sym '{', .sym '}',
             .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] ||
     rhs == [.sym '(', .ident "code", .sym ')',
             .ident "do", .sym '{',
             .ident "fprintf", .sym '(', .ident "stderr", .sym ',', .strLit, .sym ',',
             .sym '(', .ident "int", .sym ')', .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
             .ident "fflush", .sym '(', .ident "stderr", .sym ')', .sym ';',
             .ident "abort", .sym '(', .sym ')', .sym ';',
             .sym '}', .ident "while", .sym '(', .num "0", .sym ')'])) ||
  (macroName == "FMX_TRAP_MSG" &&
    (rhs == [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
             .ident "do", .sym '{',
             .sym '(', .ident "void", .sym ')', .sym '(', .ident "msg", .sym ')', .sym ';',
             .ident "FMX_TRAP", .sym '(', .ident "code", .sym ')', .sym ';',
             .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] ||
     rhs == [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
             .ident "do", .sym '{',
             .sym '(', .ident "void", .sym ')', .sym '(', .ident "code", .sym ')', .sym ';',
             .ident "fprintf", .sym '(', .ident "stderr", .sym ',', .strLit, .sym ',',
             .sym '(', .ident "msg", .sym ')', .sym ')', .sym ';',
             .ident "fflush", .sym '(', .ident "stderr", .sym ')', .sym ';',
             .ident "abort", .sym '(', .sym ')', .sym ';',
             .sym '}', .ident "while", .sym '(', .num "0", .sym ')'])) ||
  (macroName == "FMX_UNREACHABLE" &&
    rhs == [.sym '(', .sym ')', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_UNREACHABLE", .sym ')'])

/-- Combined exact token-level whitelist for standard `emit_expr.fmx` / `emit_expr_types.fmx`
top-level preamble macros. -/
def isWhitelistedPreambleDefine (macroName : String) (rhs : List Tok) : Bool :=
  isWhitelistedLinkNameDefine macroName rhs ||
  isWhitelistedTrapPreambleDefine macroName rhs ||
  (macroName == "FMX_MMIO_BARRIER" &&
    rhs == [.sym '(', .sym ')', .ident "__asm__", .ident "__volatile__",
            .sym '(', .strLit, .sym ':', .sym ':', .sym ':', .strLit, .sym ')']) ||
  (macroName == "FMX_DEFINE_VOLATILE_RW" &&
    rhs == [.sym '(', .ident "TAG", .sym ',', .ident "T", .sym ',', .ident "ALIGN", .sym ')',
            .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "T",
            .ident "fmx_vol_read_", .sym '#', .sym '#', .ident "TAG",
            .sym '(', .ident "const", .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ')',
            .sym '{',
            .ident "T", .ident "v", .sym ';',
            .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
            .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
            .sym '&',
            .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
            .sym '-', .num "1u", .sym ')', .sym ')',
            .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
            .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
            .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
            .ident "v", .sym '=', .sym '*', .sym '(', .ident "const", .ident "volatile",
            .ident "T", .sym '*', .sym ')', .ident "p", .sym ';',
            .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
            .ident "return", .ident "v", .sym ';',
            .sym '}',
            .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "void",
            .ident "fmx_vol_write_", .sym '#', .sym '#', .ident "TAG",
            .sym '(', .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ',',
            .ident "T", .ident "v", .sym ')',
            .sym '{',
            .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
            .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
            .sym '&',
            .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
            .sym '-', .num "1u", .sym ')', .sym ')',
            .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
            .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
            .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
            .sym '*', .sym '(', .ident "volatile", .ident "T", .sym '*', .sym ')', .ident "p",
            .sym '=', .ident "v", .sym ';',
            .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
            .sym '}'])

/-- Audit all `#define` directives in a C file against forbidden trap/evasion macros and
audited `@flatten` function names, whitelisting ONLY the exact top-level `emit_expr.fmx` /
`emit_expr_types.fmx` preamble macros (`FMX_LINK_NAME`, `FMX_TRAP`, `FMX_TRAP_MSG`,
`FMX_UNREACHABLE`, `FMX_MMIO_BARRIER`, `FMX_DEFINE_VOLATILE_RW`). -/
def auditCDefineList (auditedNames : List String) :
    List (String × List Tok) → CrossCheckResult
  | [] => .ok
  | (macroName, rhs) :: rest =>
      if forbiddenDefineNames.contains macroName ||
         auditedNames.contains macroName ||
         auditedNames.any (fun n => "fmx_" ++ n == macroName) then
        .invalid (.forbiddenCDefine macroName)
      else if isWhitelistedPreambleDefine macroName rhs then
        auditCDefineList auditedNames rest
      else
        match findForbiddenRhsIdent rhs with
        | some target => .invalid (.forbiddenCDefineAlias macroName target)
        | none => auditCDefineList auditedNames rest

/-- File-wide C `#define` macro hygiene audit. -/
def auditCDefines (auditedNames : List String) (cToks : List Tok) : CrossCheckResult :=
  auditCDefineList auditedNames (extractCDefines cToks)

/-- Declarative C `#define` hygiene invariant: every `#define` directive neither redefines
a forbidden/audited name, nor aliases a forbidden identifier unless it is an exact
whitelisted `emit_expr.fmx` preamble macro. -/
def CDefineHygiene (auditedNames : List String) (d : String × List Tok) : Prop :=
  forbiddenDefineNames.contains d.1 = false ∧
  auditedNames.contains d.1 = false ∧
  auditedNames.any (fun n => "fmx_" ++ n == d.1) = false ∧
  (isWhitelistedPreambleDefine d.1 d.2 = true ∨ findForbiddenRhsIdent d.2 = none)

private theorem auditCDefineList_sound (auditedNames : List String) :
    ∀ (defs : List (String × List Tok)),
      auditCDefineList auditedNames defs = .ok →
      ∀ d ∈ defs, CDefineHygiene auditedNames d
  | [], _, _, hd => by cases hd
  | (macroName, rhs) :: rest, h, d, hd => by
      simp only [auditCDefineList] at h
      split at h
      · cases h
      · rename_i hNotBad
        have hNotForb : forbiddenDefineNames.contains macroName = false := by
          cases h1 : forbiddenDefineNames.contains macroName
          · rfl
          · exfalso; apply hNotBad; simp only [h1, Bool.true_or]
        have hNotAud : auditedNames.contains macroName = false := by
          cases h2 : auditedNames.contains macroName
          · rfl
          · exfalso; apply hNotBad; simp only [h2, Bool.or_true, Bool.true_or]
        have hNotPref : auditedNames.any (fun n => "fmx_" ++ n == macroName) = false := by
          cases h3 : auditedNames.any (fun n => "fmx_" ++ n == macroName)
          · rfl
          · exfalso; apply hNotBad; simp only [h3, Bool.or_true]
        split at h
        · rename_i hWl
          cases hd with
          | head => exact ⟨hNotForb, hNotAud, hNotPref, Or.inl hWl⟩
          | tail _ hmem => exact auditCDefineList_sound auditedNames rest h d hmem
        · cases hFind : findForbiddenRhsIdent rhs with
          | some target => simp [hFind] at h
          | none =>
              simp only [hFind] at h
              cases hd with
              | head => exact ⟨hNotForb, hNotAud, hNotPref, Or.inr hFind⟩
              | tail _ hmem => exact auditCDefineList_sound auditedNames rest h d hmem

/-- Soundness Theorem (`auditCDefines_sound`):
If `auditCDefines auditedNames cToks = .ok`, then every `#define` directive in `cToks`
satisfies `CDefineHygiene` (no forbidden/audited redefinitions, and no forbidden RHS
identifier except the exact whitelisted `FMX_LINK_NAME(sym) __asm__(sym)` preamble). -/
theorem auditCDefines_sound (auditedNames : List String) (cToks : List Tok)
    (h : auditCDefines auditedNames cToks = .ok) :
    ∀ d ∈ extractCDefines cToks, CDefineHygiene auditedNames d :=
  auditCDefineList_sound auditedNames (extractCDefines cToks) h

/-! ### 5a. Fail-Closed `FMX_PREAMBLE_ABI` Manifest Consumer (`fermix-formal#97`)

Replaces ad-hoc manual preamble macro whitelists with a versioned, FNV-1a-checksummed
`FMX_PREAMBLE_ABI` manifest contract. Upstream `fermix@62fd733` does not yet emit a standalone
manifest JSON file (its macros live in `bootstrap/stage1/src/emit_expr_types.fmx`); this module
defines the fail-closed consumer contract and pins the `fermix@62fd733` reference manifest
(including `fermix_trap_code`) while keeping `FMX_TRAP` / `FMX_TRAP_MSG` / `fermix_trap_code`
strictly banned inside audited `@flatten` C bodies.
-/

/-- Canonical schema tag for `FMX_PREAMBLE_ABI` manifests. -/
def PREAMBLE_ABI_SCHEMA : String := "FMX_PREAMBLE_ABI"

/-- Supported `FMX_PREAMBLE_ABI` manifest version. -/
def PREAMBLE_ABI_VERSION : Nat := 1

/-- One exact macro definition authorized by an `FMX_PREAMBLE_ABI` manifest. -/
structure PreambleMacroEntry where
  name : String
  rhs : List Tok
  deriving DecidableEq, Repr, BEq

/-- Versioned, checksummed `FMX_PREAMBLE_ABI` manifest consumed fail-closed by `SourceCrossCheck`. -/
structure PreambleAbiManifest where
  schema : String
  version : Nat
  compilerAbi : String
  checksum : String
  macros : List PreambleMacroEntry
  deriving DecidableEq, Repr, BEq

/-- Canonical ASCII encoding of a single `Tok` for manifest checksumming. -/
private def serializeTokLine : Tok → String
  | .ident s => "I:" ++ s ++ "\n"
  | .num s => "N:" ++ s ++ "\n"
  | .sym c => "S:" ++ String.ofList [c] ++ "\n"
  | .strLit => "Q\n"
  | .charLit => "C\n"
  | .newline => "L\n"

/-- Deterministic canonical serialization of a `PreambleAbiManifest` (excluding `checksum`). -/
def serializePreambleManifest (m : PreambleAbiManifest) : String :=
  let hdr := "FMX_PREAMBLE_ABI\nv=" ++ toString m.version ++ "\nabi=" ++ m.compilerAbi ++ "\n"
  let body := m.macros.foldl (fun acc entry =>
    let toksStr := entry.rhs.foldl (fun ts t => ts ++ serializeTokLine t) ""
    acc ++ "M:" ++ entry.name ++ "\n" ++ toksStr ++ "E\n") ""
  hdr ++ body

private def preambleFnv1aOffset : BitVec 32 := 0x811C9DC5#32
private def preambleFnv1aPrime : BitVec 32 := 0x01000193#32

private def preambleHexChar (n : Nat) : Char :=
  let d := n &&& 0xF
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def formatHex8Lower (v : BitVec 32) : String :=
  let n := v.toNat
  String.ofList
    [ preambleHexChar (n >>> 28)
    , preambleHexChar (n >>> 24)
    , preambleHexChar (n >>> 20)
    , preambleHexChar (n >>> 16)
    , preambleHexChar (n >>> 12)
    , preambleHexChar (n >>> 8)
    , preambleHexChar (n >>> 4)
    , preambleHexChar n ]

private def fnv1a32StrStep (h : BitVec 32) (s : String) : BitVec 32 :=
  s.toList.foldl (fun acc c => (acc ^^^ (BitVec.ofNat 8 c.toNat).zeroExtend 32) * preambleFnv1aPrime) h

private def fnv1a32TokStep (h : BitVec 32) : Tok → BitVec 32
  | .ident s => fnv1a32StrStep (fnv1a32StrStep (fnv1a32StrStep h "I:") s) "\n"
  | .num s => fnv1a32StrStep (fnv1a32StrStep (fnv1a32StrStep h "N:") s) "\n"
  | .sym c =>
      let h1 := fnv1a32StrStep h "S:"
      let h2 := (h1 ^^^ (BitVec.ofNat 8 c.toNat).zeroExtend 32) * preambleFnv1aPrime
      fnv1a32StrStep h2 "\n"
  | .strLit => fnv1a32StrStep h "Q\n"
  | .charLit => fnv1a32StrStep h "C\n"
  | .newline => fnv1a32StrStep h "L\n"

/-- Compute the canonical 8-char lowercase hex FNV-1a 32-bit digest of `m` (streaming byte-for-byte
identical to hashing `serializePreambleManifest m`). -/
def computePreambleManifestChecksum (m : PreambleAbiManifest) : String :=
  let h0 := fnv1a32StrStep preambleFnv1aOffset "FMX_PREAMBLE_ABI\nv="
  let h1 := fnv1a32StrStep h0 (toString m.version)
  let h2 := fnv1a32StrStep h1 "\nabi="
  let h3 := fnv1a32StrStep h2 m.compilerAbi
  let h4 := fnv1a32StrStep h3 "\n"
  let hFinal := m.macros.foldl (fun acc entry =>
    let ha := fnv1a32StrStep (fnv1a32StrStep (fnv1a32StrStep acc "M:") entry.name) "\n"
    let hb := entry.rhs.foldl fnv1a32TokStep ha
    fnv1a32StrStep hb "E\n") h4
  formatHex8Lower hFinal

/-- Check whether a manifest entry name is free of newlines/empty strings and does not
collide with forbidden trap/abort names or audited `@flatten` function names. -/
private def checkPreambleEntry (auditedNames : List String) (entry : PreambleMacroEntry) :
    CrossCheckResult :=
  if entry.name.isEmpty || entry.rhs.isEmpty ||
     entry.name.toList.any (fun c => c == '\n' || c == '\r') then
    .invalid (.preambleManifestInvalidEntry entry.name)
  else if forbiddenDefineNames.contains entry.name ||
          auditedNames.contains entry.name ||
          auditedNames.any (fun n => "fmx_" ++ n == entry.name) then
    .invalid (.forbiddenCDefine entry.name)
  else
    .ok

private def checkPreambleEntries (auditedNames : List String) :
    List PreambleMacroEntry → CrossCheckResult
  | [] => .ok
  | e :: rest =>
    match checkPreambleEntry auditedNames e with
    | .invalid f => .invalid f
    | .ok => checkPreambleEntries auditedNames rest

/-- Fail-closed validator for an `FMX_PREAMBLE_ABI` manifest: rejects schema mismatch,
version drift, empty compiler ABI, checksum mismatch, empty macro list, malformed entries,
and any attempt to whitelist forbidden or audited function names. -/
def validatePreambleManifest (auditedNames : List String) (m : PreambleAbiManifest) :
    CrossCheckResult :=
  if m.schema != PREAMBLE_ABI_SCHEMA then
    .invalid (.preambleManifestBadSchema m.schema)
  else if m.version != PREAMBLE_ABI_VERSION then
    .invalid (.preambleManifestBadVersion m.version)
  else if m.compilerAbi.isEmpty then
    .invalid (.preambleManifestBadAbi m.compilerAbi)
  else if m.macros.isEmpty then
    .invalid .preambleManifestEmpty
  else
    let computed := computePreambleManifestChecksum m
    if m.checksum != computed then
      .invalid (.preambleManifestBadChecksum m.checksum computed)
    else
      checkPreambleEntries auditedNames m.macros

/-- Declarative validity invariant for a consumed `FMX_PREAMBLE_ABI` manifest. -/
def PreambleManifestValid (auditedNames : List String) (m : PreambleAbiManifest) : Prop :=
  m.schema = PREAMBLE_ABI_SCHEMA ∧
  m.version = PREAMBLE_ABI_VERSION ∧
  m.compilerAbi ≠ "" ∧
  m.macros ≠ [] ∧
  m.checksum = computePreambleManifestChecksum m ∧
  (∀ entry ∈ m.macros,
    entry.name ≠ "" ∧
    entry.rhs ≠ [] ∧
    forbiddenDefineNames.contains entry.name = false ∧
    auditedNames.contains entry.name = false ∧
    auditedNames.any (fun n => "fmx_" ++ n == entry.name) = false)

private theorem checkPreambleEntries_sound (auditedNames : List String) :
    ∀ (entries : List PreambleMacroEntry),
      checkPreambleEntries auditedNames entries = .ok →
      ∀ entry ∈ entries,
        entry.name ≠ "" ∧
        entry.rhs ≠ [] ∧
        forbiddenDefineNames.contains entry.name = false ∧
        auditedNames.contains entry.name = false ∧
        auditedNames.any (fun n => "fmx_" ++ n == entry.name) = false
  | [], _, _, he => by cases he
  | e :: rest, h, entry, he => by
    simp only [checkPreambleEntries] at h
    cases hc : checkPreambleEntry auditedNames e with
    | invalid f => simp [hc] at h
    | ok =>
      simp only [hc] at h
      cases he with
      | head =>
        unfold checkPreambleEntry at hc
        split at hc
        · cases hc
        · rename_i hNotInv
          split at hc
          · cases hc
          · rename_i hNotBad
            have hNameNe : e.name ≠ "" := by
              intro hE; apply hNotInv; simp [hE]
            have hRhsNe : e.rhs ≠ [] := by
              intro hE; apply hNotInv; simp [hE]
            have hNotForb : forbiddenDefineNames.contains e.name = false := by
              cases h1 : forbiddenDefineNames.contains e.name
              · rfl
              · rw [h1] at hNotBad; simp at hNotBad
            have hNotAud : auditedNames.contains e.name = false := by
              cases h2 : auditedNames.contains e.name
              · rfl
              · rw [h2] at hNotBad; simp at hNotBad
            have hNotPref : auditedNames.any (fun n => "fmx_" ++ n == e.name) = false := by
              cases h3 : auditedNames.any (fun n => "fmx_" ++ n == e.name)
              · rfl
              · rw [h3] at hNotBad; simp at hNotBad
            exact ⟨hNameNe, hRhsNe, hNotForb, hNotAud, hNotPref⟩
      | tail _ hmem =>
        exact checkPreambleEntries_sound auditedNames rest h entry hmem

theorem validatePreambleManifest_sound (auditedNames : List String) (m : PreambleAbiManifest)
    (h : validatePreambleManifest auditedNames m = .ok) :
    PreambleManifestValid auditedNames m := by
  unfold validatePreambleManifest at h
  by_cases hS : m.schema != PREAMBLE_ABI_SCHEMA
  · simp [hS] at h
  · simp only [hS] at h
    by_cases hV : m.version != PREAMBLE_ABI_VERSION
    · simp [hV] at h
    · simp only [hV] at h
      by_cases hA : m.compilerAbi.isEmpty = true
      · simp [hA] at h
      · simp only [hA] at h
        by_cases hM : m.macros.isEmpty = true
        · simp [hM] at h
        · simp only [hM] at h
          by_cases hC : m.checksum != computePreambleManifestChecksum m
          · simp [hC] at h
          · simp only [hC] at h
            refine ⟨by simpa using hS, by simpa using hV,
              by intro hE; simp [hE] at hA,
              by intro hE; simp [hE] at hM,
              by simpa using hC,
              checkPreambleEntries_sound auditedNames m.macros h⟩

/-- Check whether `(macroName, rhs)` matches an authorized entry verbatim in `m`. -/
def isManifestAuthorizedDefine (m : PreambleAbiManifest) (macroName : String) (rhs : List Tok) :
    Bool :=
  m.macros.any (fun entry => entry.name == macroName && entry.rhs == rhs)

private def auditCDefineListAgainstManifest (m : PreambleAbiManifest) (auditedNames : List String) :
    List (String × List Tok) → CrossCheckResult
  | [] => .ok
  | (macroName, rhs) :: rest =>
    if forbiddenDefineNames.contains macroName ||
       auditedNames.contains macroName ||
       auditedNames.any (fun n => "fmx_" ++ n == macroName) then
      .invalid (.forbiddenCDefine macroName)
    else if isManifestAuthorizedDefine m macroName rhs then
      auditCDefineListAgainstManifest m auditedNames rest
    else
      match findForbiddenRhsIdent rhs with
      | some target => .invalid (.forbiddenCDefineAlias macroName target)
      | none => auditCDefineListAgainstManifest m auditedNames rest

/-- Audit a list of `(macroName, rhs)` `#define` directives against a manifest fail-closed. -/
def auditCDefineListWithManifest (m : PreambleAbiManifest) (auditedNames : List String)
    (defs : List (String × List Tok)) : CrossCheckResult :=
  match validatePreambleManifest auditedNames m with
  | .invalid f => .invalid f
  | .ok => auditCDefineListAgainstManifest m auditedNames defs

/-- Audit all `#define` directives in a lexed C file against an `FMX_PREAMBLE_ABI` manifest. -/
def auditCDefinesWithManifest (m : PreambleAbiManifest) (auditedNames : List String)
    (cToks : List Tok) : CrossCheckResult :=
  auditCDefineListWithManifest m auditedNames (extractCDefines cToks)

/-- Declarative hygiene invariant for manifest-governed C `#define` directives. -/
def CDefineHygieneWithManifest (m : PreambleAbiManifest) (auditedNames : List String)
    (d : String × List Tok) : Prop :=
  forbiddenDefineNames.contains d.1 = false ∧
  auditedNames.contains d.1 = false ∧
  auditedNames.any (fun n => "fmx_" ++ n == d.1) = false ∧
  (isManifestAuthorizedDefine m d.1 d.2 = true ∨ findForbiddenRhsIdent d.2 = none)

private theorem auditCDefineListAgainstManifest_sound (m : PreambleAbiManifest)
    (auditedNames : List String) :
    ∀ (defs : List (String × List Tok)),
      auditCDefineListAgainstManifest m auditedNames defs = .ok →
      ∀ d ∈ defs, CDefineHygieneWithManifest m auditedNames d
  | [], _, _, hd => by cases hd
  | (macroName, rhs) :: rest, h, d, hd => by
    simp only [auditCDefineListAgainstManifest] at h
    split at h
    · cases h
    · rename_i hNotBad
      have hNotForb : forbiddenDefineNames.contains macroName = false := by
        cases h1 : forbiddenDefineNames.contains macroName
        · rfl
        · rw [h1] at hNotBad; simp at hNotBad
      have hNotAud : auditedNames.contains macroName = false := by
        cases h2 : auditedNames.contains macroName
        · rfl
        · rw [h2] at hNotBad; simp at hNotBad
      have hNotPref : auditedNames.any (fun n => "fmx_" ++ n == macroName) = false := by
        cases h3 : auditedNames.any (fun n => "fmx_" ++ n == macroName)
        · rfl
        · rw [h3] at hNotBad; simp at hNotBad
      split at h
      · rename_i hAuth
        cases hd with
        | head => exact ⟨hNotForb, hNotAud, hNotPref, Or.inl hAuth⟩
        | tail _ hmem => exact auditCDefineListAgainstManifest_sound m auditedNames rest h d hmem
      · cases hFind : findForbiddenRhsIdent rhs with
        | some target => simp [hFind] at h
        | none =>
          simp only [hFind] at h
          cases hd with
          | head => exact ⟨hNotForb, hNotAud, hNotPref, Or.inr hFind⟩
          | tail _ hmem => exact auditCDefineListAgainstManifest_sound m auditedNames rest h d hmem

/-- **Manifest-Governed `#define` Hygiene Soundness**: If `auditCDefinesWithManifest` passes,
then the manifest itself passed `PreambleManifestValid` AND every `#define` satisfies
`CDefineHygieneWithManifest`. -/
theorem auditCDefinesWithManifest_sound (m : PreambleAbiManifest) (auditedNames : List String)
    (cToks : List Tok) (h : auditCDefinesWithManifest m auditedNames cToks = .ok) :
    PreambleManifestValid auditedNames m ∧
    ∀ d ∈ extractCDefines cToks, CDefineHygieneWithManifest m auditedNames d := by
  unfold auditCDefinesWithManifest auditCDefineListWithManifest at h
  cases hMan : validatePreambleManifest auditedNames m with
  | invalid f => simp [hMan] at h
  | ok =>
    simp only [hMan] at h
    exact ⟨validatePreambleManifest_sound auditedNames m hMan,
           auditCDefineListAgainstManifest_sound m auditedNames (extractCDefines cToks) h⟩

/-- Reference `FMX_PREAMBLE_ABI` v1 macro entries mirroring `fermix@62fd733`
`bootstrap/stage1/src/emit_expr_types.fmx` (note: upstream `fermix` does not yet emit a
standalone `FMX_PREAMBLE_ABI` manifest artifact; freestanding `FMX_TRAP` uses
`fermix_trap_code`). -/
def fermix62fd733PreambleEntries : List PreambleMacroEntry :=
  [ { name := "FMX_LINK_NAME"
    , rhs := [.sym '(', .ident "sym", .sym ')', .ident "__asm__", .sym '(', .ident "sym", .sym ')'] }
  , { name := "FMX_TRAP"
    , rhs := [.sym '(', .ident "code", .sym ')',
              .ident "do", .sym '{',
              .ident "fermix_trap_code", .sym '(', .sym '(', .ident "uint32_t", .sym ')',
              .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
              .ident "for", .sym '(', .sym ';', .sym ';', .sym ')', .sym '{', .sym '}',
              .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
  , { name := "FMX_TRAP"
    , rhs := [.sym '(', .ident "code", .sym ')',
              .ident "do", .sym '{',
              .ident "fprintf", .sym '(', .ident "stderr", .sym ',', .strLit, .sym ',',
              .sym '(', .ident "int", .sym ')', .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
              .ident "fflush", .sym '(', .ident "stderr", .sym ')', .sym ';',
              .ident "abort", .sym '(', .sym ')', .sym ';',
              .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
  , { name := "FMX_TRAP_MSG"
    , rhs := [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
              .ident "do", .sym '{',
              .sym '(', .ident "void", .sym ')', .sym '(', .ident "msg", .sym ')', .sym ';',
              .ident "FMX_TRAP", .sym '(', .ident "code", .sym ')', .sym ';',
              .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
  , { name := "FMX_TRAP_MSG"
    , rhs := [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
              .ident "do", .sym '{',
              .sym '(', .ident "void", .sym ')', .sym '(', .ident "code", .sym ')', .sym ';',
              .ident "fprintf", .sym '(', .ident "stderr", .sym ',', .strLit, .sym ',',
              .sym '(', .ident "msg", .sym ')', .sym ')', .sym ';',
              .ident "fflush", .sym '(', .ident "stderr", .sym ')', .sym ';',
              .ident "abort", .sym '(', .sym ')', .sym ';',
              .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
  , { name := "FMX_UNREACHABLE"
    , rhs := [.sym '(', .sym ')', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_UNREACHABLE", .sym ')'] }
  , { name := "FMX_MMIO_BARRIER"
    , rhs := [.sym '(', .sym ')', .ident "__asm__", .ident "__volatile__",
              .sym '(', .strLit, .sym ':', .sym ':', .sym ':', .strLit, .sym ')'] }
  , { name := "FMX_DEFINE_VOLATILE_RW"
    , rhs := [.sym '(', .ident "TAG", .sym ',', .ident "T", .sym ',', .ident "ALIGN", .sym ')',
              .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "T",
              .ident "fmx_vol_read_", .sym '#', .sym '#', .ident "TAG",
              .sym '(', .ident "const", .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ')',
              .sym '{',
              .ident "T", .ident "v", .sym ';',
              .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
              .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
              .sym '&',
              .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
              .sym '-', .num "1u", .sym ')', .sym ')',
              .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
              .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
              .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
              .ident "v", .sym '=', .sym '*', .sym '(', .ident "const", .ident "volatile",
              .ident "T", .sym '*', .sym ')', .ident "p", .sym ';',
              .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
              .ident "return", .ident "v", .sym ';',
              .sym '}',
              .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "void",
              .ident "fmx_vol_write_", .sym '#', .sym '#', .ident "TAG",
              .sym '(', .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ',',
              .ident "T", .ident "v", .sym ')',
              .sym '{',
              .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
              .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
              .sym '&',
              .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
              .sym '-', .num "1u", .sym ')', .sym ')',
              .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
              .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
              .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
              .sym '*', .sym '(', .ident "volatile", .ident "T", .sym '*', .sym ')', .ident "p",
              .sym '=', .ident "v", .sym ';',
              .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
              .sym '}'] } ]

/-- Helper to construct a checksummed `FMX_PREAMBLE_ABI` v1 manifest from entries. -/
def mkPreambleAbiManifest (compilerAbi : String) (entries : List PreambleMacroEntry) :
    PreambleAbiManifest :=
  let draft : PreambleAbiManifest :=
    { schema := PREAMBLE_ABI_SCHEMA
    , version := PREAMBLE_ABI_VERSION
    , compilerAbi := compilerAbi
    , checksum := ""
    , macros := entries }
  { draft with checksum := computePreambleManifestChecksum draft }

/-- Consumer-side reference `FMX_PREAMBLE_ABI` v1 manifest matching `fermix@62fd733`. -/
def fermix62fd733PreambleManifest : PreambleAbiManifest :=
  mkPreambleAbiManifest "1.0.0-beta.2" fermix62fd733PreambleEntries

/-- Parsed top-level C function definition. -/
structure CFnDef where
  name : String
  body : List Tok
  guardCount : Nat
  returnCount : Nat
  deriving DecidableEq, Repr, BEq

/-- Whether a C function name matches a `.fmx` function name (exact or `fmx_`-prefixed). -/
def cFnMatchesName (fmxName cName : String) : Bool :=
  cName == fmxName || cName == "fmx_" ++ fmxName

/-- Scan top-level C tokens (newlines stripped) to extract function definitions `name(...) { body }`. -/
def extractCFnsLoop : Nat → List Tok → List CFnDef → List CFnDef
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, .ident fnName :: .sym '(' :: rest, acc =>
      let (_, afterParams) := takeBalanced '(' ')' (rest.length + 1) 0 rest []
      match afterParams with
      | .sym '{' :: bodyStart =>
          let (bodyToks, afterBody) := takeBalanced '{' '}' (bodyStart.length + 1) 0 bodyStart []
          let defn : CFnDef := {
            name := fnName
            body := bodyToks
            guardCount := countIdentsIn cGuardKeywords bodyToks
            returnCount := countIdentsIn ["return"] bodyToks
          }
          extractCFnsLoop fuel afterBody (defn :: acc)
      | _ =>
          extractCFnsLoop fuel afterParams acc
  | fuel + 1, .sym '{' :: rest, acc =>
      let (_, after) := takeBalanced '{' '}' (rest.length + 1) 0 rest []
      extractCFnsLoop fuel after acc
  | fuel + 1, _ :: rest, acc =>
      extractCFnsLoop fuel rest acc

/-- Extract all top-level C function definitions from a lexed C token stream. -/
def extractCFns (cToks : List Tok) : List CFnDef :=
  let clean := dropNewlines cToks
  extractCFnsLoop (clean.length + 1) clean []

/-- Detect indirect function pointer calls `(*...)(...)` in a C function body token stream. -/
def hasIndirectFnPtrCall : List Tok → Bool
  | [] => false
  | .sym '(' :: .sym '*' :: rest =>
      let (_, afterClose) := takeBalanced '(' ')' (rest.length + 1) 0 rest []
      match afterClose with
      | .sym '(' :: _ => true
      | _ => hasIndirectFnPtrCall rest
  | _ :: rest => hasIndirectFnPtrCall rest

/-- Find the first undeclared raw/FFI call `ident(...)` in a C function body token stream. -/
def findUndeclaredCall (allowedCallees : List String) : List Tok → Option String
  | [] => none
  | .ident callee :: .sym '(' :: rest =>
      if cControlKeywords.contains callee ||
         safeCBuiltinCallees.contains callee ||
         allowedCallees.contains callee then
        findUndeclaredCall allowedCallees rest
      else
        some callee
  | _ :: rest => findUndeclaredCall allowedCallees rest

/-- Check that every token in a C body is free of forbidden trap calls, inline assembly, and `goto`. -/
def checkBodyNoForbiddenToks (fnName : String) : List Tok → CrossCheckResult
  | [] => .ok
  | .ident s :: rest =>
      if forbiddenTrapIdents.contains s then
        .invalid (.forbiddenTrapInCBody fnName s)
      else if forbiddenAsmIdents.contains s then
        .invalid (.forbiddenAsmInCBody fnName s)
      else if s == "goto" then
        .invalid (.forbiddenGotoInCBody fnName)
      else
        checkBodyNoForbiddenToks fnName rest
  | _ :: rest => checkBodyNoForbiddenToks fnName rest

/-- Full C body audit for an audited `@flatten` function:
1. Zero `fmx_idx_check`, `fermix_trap`, `abort`, `__builtin_trap`, `asm`/`__asm__`, `goto`;
2. Zero indirect function pointer calls `(*...)(...)`;
3. Zero undeclared raw/FFI calls. -/
def auditCBody (fnName : String) (allowedCallees : List String) (body : List Tok) :
    CrossCheckResult :=
  match checkBodyNoForbiddenToks fnName body with
  | .invalid f => .invalid f
  | .ok =>
      if hasIndirectFnPtrCall body then
        .invalid (.indirectFnPtrCall fnName)
      else
        match findUndeclaredCall allowedCallees body with
        | some callee => .invalid (.undeclaredRawFfiCall fnName callee)
        | none => .ok

/-- Declarative trap-free & evasion-free C body predicate. -/
def CBodyTrapFreeAndClean (allowedCallees : List String) (body : List Tok) : Prop :=
  (∀ t ∈ body,
    (∀ id ∈ forbiddenTrapIdents, t ≠ .ident id) ∧
    (∀ id ∈ forbiddenAsmIdents, t ≠ .ident id) ∧
    t ≠ .ident "goto") ∧
  hasIndirectFnPtrCall body = false ∧
  findUndeclaredCall allowedCallees body = none

private theorem checkBodyNoForbiddenToks_sound (fnName : String) :
    ∀ (body : List Tok),
      checkBodyNoForbiddenToks fnName body = .ok →
      ∀ t ∈ body,
        (∀ id ∈ forbiddenTrapIdents, t ≠ .ident id) ∧
        (∀ id ∈ forbiddenAsmIdents, t ≠ .ident id) ∧
        t ≠ .ident "goto"
  | [], _, t, ht => by cases ht
  | hd :: tl, h, t, ht => by
      cases hd with
      | ident s =>
          simp only [checkBodyNoForbiddenToks] at h
          split at h
          · cases h
          · rename_i hTrap
            split at h
            · cases h
            · rename_i hAsm
              split at h
              · cases h
              · rename_i hGoto
                cases ht with
                | head =>
                    refine ⟨?_, ?_, ?_⟩
                    · intro id hid hEq
                      cases hEq
                      exact hTrap (List.contains_iff_mem.2 hid)
                    · intro id hid hEq
                      cases hEq
                      exact hAsm (List.contains_iff_mem.2 hid)
                    · intro hEq
                      cases hEq
                      exact hGoto (by decide)
                | tail _ hmem =>
                    exact checkBodyNoForbiddenToks_sound fnName tl h t hmem
      | num _ | sym _ | strLit | charLit | newline =>
          simp only [checkBodyNoForbiddenToks] at h
          cases ht with
          | head =>
              refine ⟨?_, ?_, ?_⟩
              · intro _ _ hEq; cases hEq
              · intro _ _ hEq; cases hEq
              · intro hEq; cases hEq
          | tail _ hmem =>
              exact checkBodyNoForbiddenToks_sound fnName tl h t hmem

/-- Soundness Theorem 2 (`c_body_trap_free_sound`):
If `auditCBody fnName allowedCallees body = .ok`, then `body` contains zero forbidden trap/abort
identifiers (`fmx_idx_check`, `fermix_trap`, `abort`, `__builtin_trap`), zero inline assembly,
zero `goto`, zero indirect function pointer calls `(*...)(...)`, and zero undeclared raw/FFI calls. -/
theorem c_body_trap_free_sound (fnName : String) (allowedCallees : List String) (body : List Tok)
    (h : auditCBody fnName allowedCallees body = .ok) :
    CBodyTrapFreeAndClean allowedCallees body := by
  unfold auditCBody at h
  cases hToks : checkBodyNoForbiddenToks fnName body with
  | invalid f => simp [hToks] at h
  | ok =>
      simp only [hToks] at h
      by_cases hInd : hasIndirectFnPtrCall body = true
      · simp [hInd] at h
      · simp only [hInd, Bool.false_eq_true, ↓reduceIte] at h
        cases hCall : findUndeclaredCall allowedCallees body with
        | some callee => simp [hCall] at h
        | none =>
            exact ⟨checkBodyNoForbiddenToks_sound fnName body hToks,
                   by cases hI : hasIndirectFnPtrCall body <;> simp_all,
                   hCall⟩

/-! ## 5b. Zero-Trust Unsigned Subtraction Lower-Bound Audit (`fermix-formal#26` U2) -/

/-- Parse a single hexadecimal digit character. -/
def parseHexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a hexadecimal integer prefix (ignoring `_` separators and trailing type suffixes). -/
def parseHexPrefixAux (acc : Nat) (seenDigit : Bool) : List Char → Option Nat
  | [] => if seenDigit then some acc else none
  | '_' :: rest => parseHexPrefixAux acc seenDigit rest
  | c :: rest =>
      match parseHexDigit? c with
      | some d => parseHexPrefixAux (acc * 16 + d) true rest
      | none => if seenDigit then some acc else none

/-- Parse a decimal integer prefix (ignoring `_` separators and trailing type suffixes). -/
def parseNatPrefixAux (acc : Nat) (seenDigit : Bool) : List Char → Option Nat
  | [] => if seenDigit then some acc else none
  | '_' :: rest => parseNatPrefixAux acc seenDigit rest
  | c :: rest =>
      if c.isDigit then
        parseNatPrefixAux (acc * 10 + (c.toNat - '0'.toNat)) true rest
      else
        if seenDigit then some acc else none

/-- Parse a non-negative integer literal token (decimal or `0x...` hex). -/
def parseNatPrefix (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: rest => parseHexPrefixAux 0 false rest
  | '0' :: 'X' :: rest => parseHexPrefixAux 0 false rest
  | cs => parseNatPrefixAux 0 false cs

/-- Continue parsing a dotted identifier path such as `pkt.length`. -/
def parseDottedIdentAux (acc : String) : List Tok → String × List Tok
  | .sym '.' :: .ident field :: rest => parseDottedIdentAux (acc ++ "." ++ field) rest
  | rest => (acc, rest)

/-- Parse a dotted identifier path starting at the head of a token list. -/
def parseDottedIdent : List Tok → Option (String × List Tok)
  | .ident root :: rest => some (parseDottedIdentAux root rest)
  | _ => none

/-- Strip redundant balanced outer parentheses around an expression token slice. -/
def stripOuterParens : Nat → List Tok → List Tok
  | 0, toks => toks
  | fuel + 1, .sym '(' :: rest =>
      let (inner, after) := takeBalanced '(' ')' (rest.length + 1) 0 rest []
      if after.isEmpty then stripOuterParens fuel inner else .sym '(' :: rest
  | _, toks => toks

/-- Split a condition token slice by a top-level two-char logical operator (`&&` or `||`). -/
def splitTopLevelLogicOp (opChar : Char) :
    Nat → Nat → List Tok → List Tok → List (List Tok) → List (List Tok)
  | 0, _, _, cur, acc =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
  | _, _, [], cur, acc =>
      let acc' := if cur.isEmpty then acc else cur.reverse :: acc
      acc'.reverse
  | fuel + 1, depth, .sym c1 :: .sym c2 :: rest, cur, acc =>
      if depth == 0 && c1 == opChar && c2 == opChar then
        splitTopLevelLogicOp opChar fuel 0 rest [] (cur.reverse :: acc)
      else if c1 == '(' || c1 == '[' || c1 == '{' then
        splitTopLevelLogicOp opChar fuel (depth + 1) (.sym c2 :: rest) (.sym c1 :: cur) acc
      else if c1 == ')' || c1 == ']' || c1 == '}' then
        splitTopLevelLogicOp opChar fuel (depth - 1) (.sym c2 :: rest) (.sym c1 :: cur) acc
      else
        splitTopLevelLogicOp opChar fuel depth (.sym c2 :: rest) (.sym c1 :: cur) acc
  | fuel + 1, depth, t :: rest, cur, acc =>
      if t == .sym '(' || t == .sym '[' || t == .sym '{' then
        splitTopLevelLogicOp opChar fuel (depth + 1) rest (t :: cur) acc
      else if t == .sym ')' || t == .sym ']' || t == .sym '}' then
        splitTopLevelLogicOp opChar fuel (depth - 1) rest (t :: cur) acc
      else
        splitTopLevelLogicOp opChar fuel depth rest (t :: cur) acc

/-- Extract a proven lower bound `(varName, minVal)` when an atomic comparison holds (`true`):
supports `x >= m`, `x > m`, `x == m`, `x != 0`, `m <= x`, `m < x`, `m == x`, `0 != x`. -/
def extractPositiveAtomLowerBound (atom : List Tok) : Option (String × Nat) :=
  let clean := stripOuterParens (atom.length + 1) atom
  match parseDottedIdent clean with
  | some (varName, rest) =>
      match rest with
      | [.sym '>', .sym '=', .num mStr] =>
          (parseNatPrefix mStr).map (fun m => (varName, m))
      | [.sym '>', .num mStr] =>
          (parseNatPrefix mStr).map (fun m => (varName, m + 1))
      | [.sym '=', .sym '=', .num mStr] =>
          (parseNatPrefix mStr).map (fun m => (varName, m))
      | [.sym '!', .sym '=', .num mStr] =>
          match parseNatPrefix mStr with
          | some 0 => some (varName, 1)
          | _ => none
      | _ => none
  | none =>
      match clean with
      | .num mStr :: .sym '<' :: .sym '=' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some m, some (varName, []) => some (varName, m)
          | _, _ => none
      | .num mStr :: .sym '<' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some m, some (varName, []) => some (varName, m + 1)
          | _, _ => none
      | .num mStr :: .sym '=' :: .sym '=' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some m, some (varName, []) => some (varName, m)
          | _, _ => none
      | .num mStr :: .sym '!' :: .sym '=' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some 0, some (varName, []) => some (varName, 1)
          | _, _ => none
      | _ => none

/-- Extract a proven lower bound `(varName, minVal)` when an atomic comparison is falsified
(e.g. after an early-exit `if x < k { return ...; }` or in the `else` branch):
supports `x < m`, `x <= m`, `x == 0`, `m > x`, `m >= x`, `0 == x`. -/
def extractNegatedAtomLowerBound (atom : List Tok) : Option (String × Nat) :=
  let clean := stripOuterParens (atom.length + 1) atom
  match parseDottedIdent clean with
  | some (varName, rest) =>
      match rest with
      | [.sym '<', .num mStr] =>
          (parseNatPrefix mStr).map (fun m => (varName, m))
      | [.sym '<', .sym '=', .num mStr] =>
          (parseNatPrefix mStr).map (fun m => (varName, m + 1))
      | [.sym '=', .sym '=', .num mStr] =>
          match parseNatPrefix mStr with
          | some 0 => some (varName, 1)
          | _ => none
      | _ => none
  | none =>
      match clean with
      | .num mStr :: .sym '>' :: .sym '=' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some m, some (varName, []) => some (varName, m + 1)
          | _, _ => none
      | .num mStr :: .sym '>' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some m, some (varName, []) => some (varName, m)
          | _, _ => none
      | .num mStr :: .sym '=' :: .sym '=' :: rest =>
          match parseNatPrefix mStr, parseDottedIdent rest with
          | some 0, some (varName, []) => some (varName, 1)
          | _, _ => none
      | _ => none

/-- Extract all lower bounds implied when a compound condition `c1 && c2 && ...` is true. -/
def extractPositiveBounds (condToks : List Tok) : List (String × Nat) :=
  let clean := stripOuterParens (condToks.length + 1) condToks
  let parts := splitTopLevelLogicOp '&' (clean.length + 1) 0 clean [] []
  parts.filterMap extractPositiveAtomLowerBound

/-- Extract all lower bounds implied when a compound condition `c1 || c2 || ...` is false. -/
def extractNegatedBounds (condToks : List Tok) : List (String × Nat) :=
  let clean := stripOuterParens (condToks.length + 1) condToks
  let parts := splitTopLevelLogicOp '|' (clean.length + 1) 0 clean [] []
  parts.filterMap extractNegatedAtomLowerBound

/-- True iff a block contains a top-level (depth-0) `return`, `break`, or `continue`,
guaranteeing that entering the block cannot fall through to subsequent statements. -/
def hasTopLevelExit : Nat → List Tok → Bool
  | 0, _ => false
  | _, [] => false
  | fuel + 1, .sym '{' :: rest =>
      let (_, after) := takeBalanced '{' '}' (rest.length + 1) 0 rest []
      hasTopLevelExit fuel after
  | _, .ident "return" :: _ => true
  | _, .ident "break" :: _ => true
  | _, .ident "continue" :: _ => true
  | fuel + 1, _ :: rest => hasTopLevelExit fuel rest

/-- Scan tokens of an `if` / `while` condition up to the opening `{` of its body. -/
def takeCondBeforeBrace : Nat → Nat → List Tok → List Tok → Option (List Tok × List Tok)
  | 0, _, _, _ => none
  | _, _, [], _ => none
  | fuel + 1, depth, .sym '{' :: rest, acc =>
      if depth == 0 then
        some (acc.reverse, rest)
      else
        takeCondBeforeBrace fuel (depth + 1) rest (.sym '{' :: acc)
  | fuel + 1, depth, t :: rest, acc =>
      if t == .sym '(' || t == .sym '[' then
        takeCondBeforeBrace fuel (depth + 1) rest (t :: acc)
      else if t == .sym ')' || t == .sym ']' then
        takeCondBeforeBrace fuel (depth - 1) rest (t :: acc)
      else
        takeCondBeforeBrace fuel depth rest (t :: acc)

/-- Skip optional `: <type>` annotation in a `let` / `const` binding until `=`. -/
def skipTypeAnnotationToEq : Nat → List Tok → Option (List Tok)
  | 0, _ => none
  | _, [] => none
  | _, .sym '=' :: rest => some rest
  | _, .sym ';' :: _ => none
  | fuel + 1, _ :: rest => skipTypeAnnotationToEq fuel rest

/-- Try to extract a constant non-negative integer binding `let [mut|var] x [: T] = m;`
or `const x [: T] = m;`, returning `(varName, m, remainingTokens)`. -/
def tryExtractConstBinding (toks : List Tok) : Option (String × Nat × List Tok) :=
  let afterQual :=
    match toks with
    | .ident "mut" :: r => r
    | .ident "var" :: r => r
    | r => r
  match afterQual with
  | .ident varName :: .sym '=' :: .num nStr :: .sym ';' :: rest =>
      (parseNatPrefix nStr).map (fun n => (varName, n, rest))
  | .ident varName :: .sym ':' :: rest =>
      match skipTypeAnnotationToEq (rest.length + 1) rest with
      | some (.num nStr :: .sym ';' :: rem) =>
          (parseNatPrefix nStr).map (fun n => (varName, n, rem))
      | _ => none
  | _ => none

/-- Extract all unsigned subtraction expressions `x - k` (`k > 0`) occurring inside `[...]`. -/
def extractSubIndicesFromBracket : Nat → List Tok → List (String × Nat) → List (String × Nat)
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, .ident root :: rest, acc =>
      let (varName, afterVar) := parseDottedIdentAux root rest
      match afterVar with
      | .sym '-' :: .num kStr :: rem =>
          match parseNatPrefix kStr with
          | some k =>
              if k > 0 then
                extractSubIndicesFromBracket fuel rem ((varName, k) :: acc)
              else
                extractSubIndicesFromBracket fuel rem acc
          | none => extractSubIndicesFromBracket fuel rem acc
      | _ => extractSubIndicesFromBracket fuel rest acc
  | fuel + 1, _ :: rest, acc =>
      extractSubIndicesFromBracket fuel rest acc

/-- True iff `bounds` contains a dominating lower-bound fact `varName ≥ minVal` with `k ≤ minVal`. -/
def hasDominatingLowerBound (bounds : List (String × Nat)) (varName : String) (k : Nat) : Bool :=
  bounds.any (fun (v, minVal) => v == varName && decide (k ≤ minVal))

/-- Verify every `(varName, k)` unsigned subtraction index inside a `[...]` bracket against `bounds`. -/
def checkSubIndicesAgainstBounds (fnName : String) (bounds : List (String × Nat)) :
    List (String × Nat) → CrossCheckResult
  | [] => .ok
  | (varName, k) :: rest =>
      if hasDominatingLowerBound bounds varName k then
        checkSubIndicesAgainstBounds fnName bounds rest
      else
        .invalid (.unguardedUnsignedSubIndex fnName varName k)

/-- Non-indexable Fermix keywords that may precede a `[...]` array literal or type, not an index op. -/
def nonIndexableKeywords : List String :=
  ["return", "let", "const", "mut", "var", "if", "else", "while", "for", "match", "in", "inout", "fn"]

/-- True iff token `t` can immediately precede an indexing operator `[...]`. -/
def isIndexablePrevTok : Tok → Bool
  | .ident s => !nonIndexableKeywords.contains s
  | .sym ')' => true
  | .sym ']' => true
  | _ => false

/-- Drop any active lower-bound facts for `varName` (used when `varName` is reassigned). -/
def dropBoundFor (bounds : List (String × Nat)) (varName : String) : List (String × Nat) :=
  bounds.filter (fun (v, _) => v != varName)

/-- Flow-sensitive, fuel-bounded auditor over a `@flatten` `.fmx` function body that checks every
`arr[x - k]` (`k > 0`) indexing expression for a dominating lower-bound guard `x ≥ k`. -/
def auditFmxUnsignedSubLoop (fnName : String) :
    Nat → List (String × Nat) → Bool → List Tok → CrossCheckResult
  | 0, _, _, _ => .ok
  | _, _, _, [] => .ok
  | fuel + 1, bounds, _, .ident "if" :: rest =>
      match takeCondBeforeBrace (rest.length + 1) 0 rest [] with
      | none => auditFmxUnsignedSubLoop fnName fuel bounds false rest
      | some (condToks, bodyStart) =>
          match auditFmxUnsignedSubLoop fnName fuel bounds false condToks with
          | .invalid f => .invalid f
          | .ok =>
              let (thenBody, afterThen) :=
                takeBalanced '{' '}' (bodyStart.length + 1) 0 bodyStart []
              let thenBounds := extractPositiveBounds condToks ++ bounds
              match auditFmxUnsignedSubLoop fnName fuel thenBounds false thenBody with
              | .invalid f => .invalid f
              | .ok =>
                  let negBounds := extractNegatedBounds condToks
                  let thenExits := hasTopLevelExit (thenBody.length + 1) thenBody
                  match afterThen with
                  | .ident "else" :: .sym '{' :: elseStart =>
                      let (elseBody, afterElse) :=
                        takeBalanced '{' '}' (elseStart.length + 1) 0 elseStart []
                      let elseBounds := negBounds ++ bounds
                      match auditFmxUnsignedSubLoop fnName fuel elseBounds false elseBody with
                      | .invalid f => .invalid f
                      | .ok =>
                          let postBounds := if thenExits then negBounds ++ bounds else bounds
                          auditFmxUnsignedSubLoop fnName fuel postBounds false afterElse
                  | _ =>
                      let postBounds := if thenExits then negBounds ++ bounds else bounds
                      auditFmxUnsignedSubLoop fnName fuel postBounds false afterThen
  | fuel + 1, bounds, _, .ident "while" :: rest =>
      match takeCondBeforeBrace (rest.length + 1) 0 rest [] with
      | none => auditFmxUnsignedSubLoop fnName fuel bounds false rest
      | some (condToks, bodyStart) =>
          match auditFmxUnsignedSubLoop fnName fuel bounds false condToks with
          | .invalid f => .invalid f
          | .ok =>
              let (loopBody, afterLoop) :=
                takeBalanced '{' '}' (bodyStart.length + 1) 0 bodyStart []
              let loopBounds := extractPositiveBounds condToks ++ bounds
              match auditFmxUnsignedSubLoop fnName fuel loopBounds false loopBody with
              | .invalid f => .invalid f
              | .ok => auditFmxUnsignedSubLoop fnName fuel bounds false afterLoop
  | fuel + 1, bounds, _, .ident "let" :: rest =>
      match tryExtractConstBinding rest with
      | some (varName, n, rem) =>
          let bounds' := (varName, n) :: dropBoundFor bounds varName
          auditFmxUnsignedSubLoop fnName fuel bounds' false rem
      | none => auditFmxUnsignedSubLoop fnName fuel bounds false rest
  | fuel + 1, bounds, _, .ident "const" :: rest =>
      match tryExtractConstBinding rest with
      | some (varName, n, rem) =>
          let bounds' := (varName, n) :: dropBoundFor bounds varName
          auditFmxUnsignedSubLoop fnName fuel bounds' false rem
      | none => auditFmxUnsignedSubLoop fnName fuel bounds false rest
  | fuel + 1, bounds, _, .sym '{' :: rest =>
      let (inner, after) := takeBalanced '{' '}' (rest.length + 1) 0 rest []
      match auditFmxUnsignedSubLoop fnName fuel bounds false inner with
      | .invalid f => .invalid f
      | .ok => auditFmxUnsignedSubLoop fnName fuel bounds false after
  | fuel + 1, bounds, true, .sym '[' :: rest =>
      let (idxToks, afterBracket) := takeBalanced '[' ']' (rest.length + 1) 0 rest []
      let subIndices := extractSubIndicesFromBracket (idxToks.length + 1) idxToks []
      match checkSubIndicesAgainstBounds fnName bounds subIndices with
      | .invalid f => .invalid f
      | .ok =>
          match auditFmxUnsignedSubLoop fnName fuel bounds false idxToks with
          | .invalid f => .invalid f
          | .ok => auditFmxUnsignedSubLoop fnName fuel bounds true afterBracket
  | fuel + 1, bounds, _, .ident varName :: .sym '=' :: t2 :: rest =>
      if t2 == .sym '=' then
        auditFmxUnsignedSubLoop fnName fuel bounds false (t2 :: rest)
      else
        let bounds' := dropBoundFor bounds varName
        auditFmxUnsignedSubLoop fnName fuel bounds' false (t2 :: rest)
  | fuel + 1, bounds, _, .ident varName :: .sym '-' :: .sym '=' :: rest =>
      let bounds' := dropBoundFor bounds varName
      auditFmxUnsignedSubLoop fnName fuel bounds' false rest
  | fuel + 1, bounds, _, t :: rest =>
      auditFmxUnsignedSubLoop fnName fuel bounds (isIndexablePrevTok t) rest

/-- Entry point for zero-trust unsigned subtraction lower-bound auditing on a `@flatten` `.fmx` body. -/
def auditFmxUnsignedSubBounds (fnName : String) (body : List Tok) : CrossCheckResult :=
  auditFmxUnsignedSubLoop fnName (body.length + 1) [] false body

/-- Declarative predicate: every unsigned subtraction index `arr[x - k]` (`k > 0`) in `body`
is dominated by a verified lower-bound guard `x ≥ k`. -/
def FmxUnsignedSubGuarded (fnName : String) (body : List Tok) : Prop :=
  auditFmxUnsignedSubBounds fnName body = .ok

/-! ## 6. Control-Flow Guard & `defer` Skeleton Alignment & Full Cross-Checker -/

/-- Declarative skeleton alignment invariant between `.fmx`, `.c`, and the witness. -/
def SkeletonAligned (fmxFn : FmxFnSig) (cFn : CFnDef) (wFn : WitnessFnSpec) : Prop :=
  fmxFn.guardCount ≤ cFn.guardCount ∧
  fmxFn.returnCount ≤ cFn.returnCount ∧
  (fmxFn.deferCount > 0 → 1 ≤ cFn.returnCount) ∧
  (∀ g, wFn.expectedGuardCount = some g → fmxFn.guardCount = g ∧ g ≤ cFn.guardCount) ∧
  (∀ d, wFn.expectedDeferCount = some d → fmxFn.deferCount = d) ∧
  (∀ r, wFn.expectedReturnCount = some r → fmxFn.returnCount = r ∧ r ≤ cFn.returnCount)

/-- Check optional expected guard count against `.fmx` and `.c` guard counts. -/
def checkExpectedGuard (fnName : String) (fmxG cG : Nat) : Option Nat → CrossCheckResult
  | none => .ok
  | some g =>
      if fmxG == g && decide (g ≤ cG) then .ok
      else .invalid (.guardSkeletonMismatch fnName fmxG cG)

/-- Check optional expected `defer` count against `.fmx` `defer`/`errdefer` count. -/
def checkExpectedDefer (fnName : String) (fmxD : Nat) : Option Nat → CrossCheckResult
  | none => .ok
  | some d =>
      if fmxD == d then .ok
      else .invalid (.deferSkeletonMismatch fnName fmxD d)

/-- Check optional expected return count against `.fmx` and `.c` return counts. -/
def checkExpectedReturn (fnName : String) (fmxR cR : Nat) : Option Nat → CrossCheckResult
  | none => .ok
  | some r =>
      if fmxR == r && decide (r ≤ cR) then .ok
      else .invalid (.returnSkeletonMismatch fnName fmxR cR)

/-- Check control-flow guard, `defer`, and return-path skeleton alignment for one `@flatten` fn. -/
def checkSkeletonAlignment (fmxFn : FmxFnSig) (cFn : CFnDef) (wFn : WitnessFnSpec) :
    CrossCheckResult :=
  if cFn.guardCount < fmxFn.guardCount then
    .invalid (.guardSkeletonMismatch wFn.name fmxFn.guardCount cFn.guardCount)
  else if cFn.returnCount < fmxFn.returnCount then
    .invalid (.returnSkeletonMismatch wFn.name fmxFn.returnCount cFn.returnCount)
  else if fmxFn.deferCount > 0 && cFn.returnCount == 0 then
    .invalid (.returnSkeletonMismatch wFn.name fmxFn.returnCount cFn.returnCount)
  else
    match checkExpectedGuard wFn.name fmxFn.guardCount cFn.guardCount wFn.expectedGuardCount with
    | .invalid f => .invalid f
    | .ok =>
        match checkExpectedDefer wFn.name fmxFn.deferCount wFn.expectedDeferCount with
        | .invalid f => .invalid f
        | .ok => checkExpectedReturn wFn.name fmxFn.returnCount cFn.returnCount wFn.expectedReturnCount

private theorem checkExpectedGuard_sound (fnName : String) (fmxG cG : Nat) (opt : Option Nat)
    (h : checkExpectedGuard fnName fmxG cG opt = .ok) :
    ∀ g, opt = some g → fmxG = g ∧ g ≤ cG := by
  intro g hg
  subst hg
  unfold checkExpectedGuard at h
  by_cases hOk : ((fmxG == g) && decide (g ≤ cG)) = true
  · simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hOk
  · simp [hOk] at h

private theorem checkExpectedDefer_sound (fnName : String) (fmxD : Nat) (opt : Option Nat)
    (h : checkExpectedDefer fnName fmxD opt = .ok) :
    ∀ d, opt = some d → fmxD = d := by
  intro d hd
  subst hd
  unfold checkExpectedDefer at h
  by_cases hOk : (fmxD == d) = true
  · simpa [beq_iff_eq] using hOk
  · simp [hOk] at h

private theorem checkExpectedReturn_sound (fnName : String) (fmxR cR : Nat) (opt : Option Nat)
    (h : checkExpectedReturn fnName fmxR cR opt = .ok) :
    ∀ r, opt = some r → fmxR = r ∧ r ≤ cR := by
  intro r hr
  subst hr
  unfold checkExpectedReturn at h
  by_cases hOk : ((fmxR == r) && decide (r ≤ cR)) = true
  · simpa [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hOk
  · simp [hOk] at h

theorem checkSkeletonAlignment_sound (fmxFn : FmxFnSig) (cFn : CFnDef) (wFn : WitnessFnSpec)
    (h : checkSkeletonAlignment fmxFn cFn wFn = .ok) :
    SkeletonAligned fmxFn cFn wFn := by
  unfold checkSkeletonAlignment at h
  by_cases hG : cFn.guardCount < fmxFn.guardCount
  · simp [hG] at h
  · simp only [hG, ↓reduceIte] at h
    by_cases hR : cFn.returnCount < fmxFn.returnCount
    · simp [hR] at h
    · simp only [hR, ↓reduceIte] at h
      by_cases hD0 : (decide (fmxFn.deferCount > 0) && (cFn.returnCount == 0)) = true
      · simp [hD0] at h
      · simp only [hD0, Bool.false_eq_true, ↓reduceIte] at h
        cases hEG : checkExpectedGuard wFn.name fmxFn.guardCount cFn.guardCount wFn.expectedGuardCount with
        | invalid f => simp [hEG] at h
        | ok =>
            simp only [hEG] at h
            cases hED : checkExpectedDefer wFn.name fmxFn.deferCount wFn.expectedDeferCount with
            | invalid f => simp [hED] at h
            | ok =>
                simp only [hED] at h
                have hDeferRet : fmxFn.deferCount > 0 → 1 ≤ cFn.returnCount := by
                  intro hPos
                  by_cases hZero : cFn.returnCount = 0
                  · exfalso; apply hD0; simp [hPos, hZero]
                  · omega
                exact ⟨by omega, by omega, hDeferRet,
                  checkExpectedGuard_sound _ _ _ _ hEG,
                  checkExpectedDefer_sound _ _ _ hED,
                  checkExpectedReturn_sound _ _ _ _ h⟩

/-- Audit all witness `@flatten` functions against extracted `.fmx` and `.c` definitions. -/
def auditFlattenCEntries
    (allowedCallees : List String)
    (fmxFlat : List FmxFnSig)
    (cFns : List CFnDef) :
    List WitnessFnSpec → CrossCheckResult
  | [] => .ok
  | wFn :: rest =>
      match fmxFlat.find? (fun f => f.name == wFn.name) with
      | none => .invalid (.phantomFlattenFnInWitness wFn.name)
      | some fmxFn =>
          match cFns.find? (fun cf => cFnMatchesName wFn.name cf.name) with
          | none => .invalid (.missingCFunction wFn.name)
          | some cFn =>
              match auditCBody wFn.name allowedCallees cFn.body with
              | .invalid f => .invalid f
              | .ok =>
                  match checkSkeletonAlignment fmxFn cFn wFn with
                  | .invalid f => .invalid f
                  | .ok =>
                      match auditFmxUnsignedSubBounds wFn.name fmxFn.body with
                      | .invalid f => .invalid f
                      | .ok => auditFlattenCEntries allowedCallees fmxFlat cFns rest

private theorem auditFlattenCEntries_sound
    (allowedCallees : List String)
    (fmxFlat : List FmxFnSig)
    (cFns : List CFnDef) :
    ∀ (witFns : List WitnessFnSpec),
      auditFlattenCEntries allowedCallees fmxFlat cFns witFns = .ok →
      ∀ wFn ∈ witFns,
        ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
          fmxFn.name = wFn.name ∧
          cFnMatchesName wFn.name cFn.name = true ∧
          CBodyTrapFreeAndClean allowedCallees cFn.body ∧
          SkeletonAligned fmxFn cFn wFn ∧
          FmxUnsignedSubGuarded wFn.name fmxFn.body
  | [], _, wFn, hw => by cases hw
  | hd :: tl, h, wFn, hw => by
      simp only [auditFlattenCEntries] at h
      cases hFmx : fmxFlat.find? (fun f => f.name == hd.name) with
      | none => simp [hFmx] at h
      | some fmxFn =>
          simp only [hFmx] at h
          cases hC : cFns.find? (fun cf => cFnMatchesName hd.name cf.name) with
          | none => simp [hC] at h
          | some cFn =>
              simp only [hC] at h
              cases hBody : auditCBody hd.name allowedCallees cFn.body with
              | invalid f => simp [hBody] at h
              | ok =>
                  simp only [hBody] at h
                  cases hSkel : checkSkeletonAlignment fmxFn cFn hd with
                  | invalid f => simp [hSkel] at h
                  | ok =>
                      simp only [hSkel] at h
                      cases hSub : auditFmxUnsignedSubBounds hd.name fmxFn.body with
                      | invalid f => simp [hSub] at h
                      | ok =>
                          simp only [hSub] at h
                          cases hw with
                          | head =>
                              refine ⟨fmxFn, List.mem_of_find?_eq_some hFmx,
                                      cFn, List.mem_of_find?_eq_some hC, ?_, ?_,
                                      c_body_trap_free_sound hd.name allowedCallees cFn.body hBody,
                                      checkSkeletonAlignment_sound fmxFn cFn hd hSkel,
                                      hSub⟩
                              · have hp := List.find?_some hFmx
                                simpa [beq_iff_eq] using hp
                              · simpa using List.find?_some hC
                          | tail _ hmem =>
                              exact auditFlattenCEntries_sound allowedCallees fmxFlat cFns tl h wFn hmem

/-- Whether a C function defined in the emitted translation unit is a monomorphized instance
of a `.fmx` function (e.g., `mix_pair__i64` for `fn mix_pair<T>`). -/
def isMonomorphOfFmx (fmxAll : List FmxFnSig) (cName : String) : Bool :=
  fmxAll.any (fun f =>
    cName.startsWith (f.name ++ "__") || cName.startsWith ("fmx_" ++ f.name ++ "__"))

/-- Compute the allowed callee list for audited `@flatten` C bodies:
witness-declared callees plus all functions defined in `.fmx` (their bare, `fmx_`-prefixed,
and same-TU monomorphized `fn__<ty>` forms). -/
def computeAllowedCallees (w : CrossCheckWitness) (fmxAll : List FmxFnSig)
    (cFns : List CFnDef) : List String :=
  let monomorphs := (cFns.filter (fun c => isMonomorphOfFmx fmxAll c.name)).map (fun c => c.name)
  w.allowedCallees ++ fmxAll.map (fun f => f.name) ++ fmxAll.map (fun f => "fmx_" ++ f.name) ++ monomorphs

/-- Top-level independent `.fmx`/`.c`/witness cross-checker. -/
def crossCheckSourceAndC (fmxSrc cSrc : String) (w : CrossCheckWitness) : CrossCheckResult :=
  let fmxToks := lexSource fmxSrc
  let cToks := lexSource cSrc
  let fmxAll := extractFmxFns fmxToks
  let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
  let witFlat := witnessFlattenFns w
  if witFlat.isEmpty then
    .invalid .noFlattenFunctionsInWitness
  else
    match checkFlattenBijection fmxFlat witFlat with
    | .invalid f => .invalid f
    | .ok =>
        match auditCDefines (witFlat.map (fun f => f.name)) cToks with
        | .invalid f => .invalid f
        | .ok =>
            let cFns := extractCFns cToks
            let allowed := computeAllowedCallees w fmxAll cFns
            auditFlattenCEntries allowed fmxFlat cFns witFlat

/-- Main Soundness Theorem (`source_cross_check_sound`):
If `crossCheckSourceAndC fmxSrc cSrc w = .ok`, then:
1. `witnessFlattenFns w` is non-empty;
2. `.fmx` `@flatten` functions and `witnessFlattenFns w` are in exact bidirectional bijection
   with verbatim parameter modifier agreement (`in`/`inout`/`byVal`);
3. `cSrc` passes `#define` macro hygiene (`auditCDefines = .ok`);
4. Every audited `@flatten` function in `w` has a matching `.fmx` declaration and emitted C
   definition whose body is trap-free, evasion-free, indirect-call-free, and undeclared-FFI-free
   (`CBodyTrapFreeAndClean`), and whose guard/`defer`/return skeleton aligns (`SkeletonAligned`). -/
theorem source_cross_check_sound (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndC fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    witFlat ≠ [] ∧
    (∀ f ∈ fmxFlat, ∃ wf ∈ witFlat, wf.name = f.name ∧
      (∀ modes, wf.paramModes = some modes → f.paramModes = modes)) ∧
    (∀ wf ∈ witFlat, ∃ f ∈ fmxFlat, f.name = wf.name) ∧
    auditCDefines (witFlat.map (fun f => f.name)) cToks = .ok ∧
    (∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf) := by
  unfold crossCheckSourceAndC at h
  dsimp only at h ⊢
  by_cases hEmpty : (witnessFlattenFns w).isEmpty = true
  · simp [hEmpty] at h
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    cases hBij : checkFlattenBijection ((extractFmxFns (lexSource fmxSrc)).filter (fun f => f.flattenAnnotated))
        (witnessFlattenFns w) with
    | invalid f => simp [hBij] at h
    | ok =>
        simp only [hBij] at h
        cases hDef : auditCDefines ((witnessFlattenFns w).map (fun f => f.name)) (lexSource cSrc) with
        | invalid f => simp [hDef] at h
        | ok =>
            simp only [hDef] at h
            have hBijSound := flatten_set_bijection_sound _ _ hBij
            have hBodySound := auditFlattenCEntries_sound
              (computeAllowedCallees w (extractFmxFns (lexSource fmxSrc)) (extractCFns (lexSource cSrc)))
              ((extractFmxFns (lexSource fmxSrc)).filter (fun f => f.flattenAnnotated))
              (extractCFns (lexSource cSrc))
              (witnessFlattenFns w) h
            exact ⟨by simpa [List.isEmpty_iff] using hEmpty,
                   hBijSound.1, hBijSound.2, rfl, fun wf hwf => by
                     rcases hBodySound wf hwf with ⟨fmxFn, hfmx, cFn, hc, h1, h2, h3, h4, _⟩
                     exact ⟨fmxFn, hfmx, cFn, hc, h1, h2, h3, h4⟩⟩

/-- Extended Soundness Theorem (`fermix-formal#26` U2 — `source_cross_check_unsigned_sub_sound`):
If `crossCheckSourceAndC fmxSrc cSrc w = .ok`, then in addition to bijection, C `#define`
hygiene, trap-free C bodies, and skeleton alignment, every audited `@flatten` function satisfies
`FmxUnsignedSubGuarded` (every `arr[x - k]` with `k > 0` has a dominating lower-bound guard). -/
theorem source_cross_check_unsigned_sub_sound (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndC fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    ∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf ∧
        FmxUnsignedSubGuarded wf.name fmxFn.body := by
  unfold crossCheckSourceAndC at h
  dsimp only at h ⊢
  by_cases hEmpty : (witnessFlattenFns w).isEmpty = true
  · simp [hEmpty] at h
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    cases hBij : checkFlattenBijection ((extractFmxFns (lexSource fmxSrc)).filter (fun f => f.flattenAnnotated))
        (witnessFlattenFns w) with
    | invalid f => simp [hBij] at h
    | ok =>
        simp only [hBij] at h
        cases hDef : auditCDefines ((witnessFlattenFns w).map (fun f => f.name)) (lexSource cSrc) with
        | invalid f => simp [hDef] at h
        | ok =>
            simp only [hDef] at h
            exact auditFlattenCEntries_sound
              (computeAllowedCallees w (extractFmxFns (lexSource fmxSrc)) (extractCFns (lexSource cSrc)))
              ((extractFmxFns (lexSource fmxSrc)).filter (fun f => f.flattenAnnotated))
              (extractCFns (lexSource cSrc))
              (witnessFlattenFns w) h

/-- Top-level independent `.fmx`/`.c`/witness cross-checker consuming a versioned, checksummed
`FMX_PREAMBLE_ABI` manifest fail-closed while preserving body-level `FMX_TRAP` / `FMX_TRAP_MSG` /
`fermix_trap_code` prohibitions. -/
def crossCheckSourceAndCWithManifest (m : PreambleAbiManifest) (fmxSrc cSrc : String)
    (w : CrossCheckWitness) : CrossCheckResult :=
  let fmxToks := lexSource fmxSrc
  let cToks := lexSource cSrc
  let fmxAll := extractFmxFns fmxToks
  let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
  let witFlat := witnessFlattenFns w
  if witFlat.isEmpty then
    .invalid .noFlattenFunctionsInWitness
  else
    match checkFlattenBijection fmxFlat witFlat with
    | .invalid f => .invalid f
    | .ok =>
      match auditCDefinesWithManifest m (witFlat.map (fun f => f.name)) cToks with
      | .invalid f => .invalid f
      | .ok =>
        let cFns := extractCFns cToks
        let allowed := computeAllowedCallees w fmxAll cFns
        auditFlattenCEntries allowed fmxFlat cFns witFlat

/-- **Manifest-Governed Source Cross-Check Soundness**:
If `crossCheckSourceAndCWithManifest m fmxSrc cSrc w = .ok`, then the `FMX_PREAMBLE_ABI`
manifest passed `PreambleManifestValid`, every `#define` passed `CDefineHygieneWithManifest`,
every audited `@flatten` function matches `.fmx` bijectively, and every audited C body satisfies
`CBodyTrapFreeAndClean` (strictly banning `FMX_TRAP`, `FMX_TRAP_MSG`, `fermix_trap`, and
`fermix_trap_code` inside function bodies). -/
theorem crossCheckSourceAndCWithManifest_sound (m : PreambleAbiManifest)
    (fmxSrc cSrc : String) (w : CrossCheckWitness)
    (h : crossCheckSourceAndCWithManifest m fmxSrc cSrc w = .ok) :
    let fmxToks := lexSource fmxSrc
    let cToks := lexSource cSrc
    let fmxAll := extractFmxFns fmxToks
    let fmxFlat := fmxAll.filter (fun f => f.flattenAnnotated)
    let witFlat := witnessFlattenFns w
    let cFns := extractCFns cToks
    let allowed := computeAllowedCallees w fmxAll cFns
    witFlat ≠ [] ∧
    PreambleManifestValid (witFlat.map (fun f => f.name)) m ∧
    (∀ d ∈ extractCDefines cToks, CDefineHygieneWithManifest m (witFlat.map (fun f => f.name)) d) ∧
    (∀ wf ∈ witFlat,
      ∃ fmxFn ∈ fmxFlat, ∃ cFn ∈ cFns,
        fmxFn.name = wf.name ∧
        cFnMatchesName wf.name cFn.name = true ∧
        CBodyTrapFreeAndClean allowed cFn.body ∧
        SkeletonAligned fmxFn cFn wf ∧
        FmxUnsignedSubGuarded wf.name fmxFn.body) := by
  unfold crossCheckSourceAndCWithManifest at h
  dsimp only at h ⊢
  by_cases hEmpty : (witnessFlattenFns w).isEmpty = true
  · simp [hEmpty] at h
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    cases hBij : checkFlattenBijection ((extractFmxFns (lexSource fmxSrc)).filter (fun f => f.flattenAnnotated))
        (witnessFlattenFns w) with
    | invalid f => simp [hBij] at h
    | ok =>
      simp only [hBij] at h
      cases hDef : auditCDefinesWithManifest m ((witnessFlattenFns w).map (fun f => f.name)) (lexSource cSrc) with
      | invalid f => simp [hDef] at h
      | ok =>
        simp only [hDef] at h
        refine ⟨by simpa [List.isEmpty_iff] using hEmpty, ?_, ?_, ?_⟩
        · exact (auditCDefinesWithManifest_sound m _ _ hDef).1
        · exact (auditCDefinesWithManifest_sound m _ _ hDef).2
        · exact auditFlattenCEntries_sound _ _ _ _ h

/-! ## 7. Kernel-Certified Positive & Adversarial Counterexample Theorems -/

section KernelWitnesses
set_option maxRecDepth 4096

/-- Compact clean `.fmx` source exercising dynamic lower-bound sub-slice (`wire[17..ct_end]`)
with a decoy `// fmx_idx_check` comment and `"fermix_trap"` string literal. -/
def sampleCleanSubsliceFmx : String :=
  "// fmx_idx_check\n@flatten\nfn f(in w: S, inout o: S, e: U) {\nlet t=\"fermix_trap\";\nif 17<=e { return 1; }\nreturn 0;\n}"

/-- Compact clean emitted `.c` matching `sampleCleanSubsliceFmx` (with decoy comment & string). -/
def sampleCleanSubsliceC : String :=
  "/* fmx_idx_check */\nint f(int w, int o, int e) {\nchar *s=\"abort (*fp)()\";\nif (17<=e) { memcpy(o,w,e); return 1; }\nreturn 0;\n}"

/-- Clean witness matching `sampleCleanSubsliceFmx`. -/
def sampleCleanSubsliceWitness : CrossCheckWitness := {
  source := "subslice_ok.fmx",
  functions := [{
    name := "f",
    flattenAnnotated := true,
    paramModes := some [.inBorrow, .inoutBorrow, .byVal],
    expectedGuardCount := some 1,
    expectedDeferCount := some 0,
    expectedReturnCount := some 2
  }]
}

/-- Positive witness: clean dynamic sub-slice `.fmx` + `.c` + witness (with decoy comments/strings)
is accepted by `crossCheckSourceAndC`. -/
theorem crossCheck_accepts_clean_dynamic_subslice :
    crossCheckSourceAndC sampleCleanSubsliceFmx sampleCleanSubsliceC sampleCleanSubsliceWitness = .ok := by
  decide

/-- Adversarial witness 1: clean JSON witness + tampered `.c` containing `fmx_idx_check` is REJECTED. -/
theorem crossCheck_rejects_tampered_c_idx_check :
    let badC := "int f(int w, int o, int e) { if (17<=e) { fmx_idx_check(17,e); return 1; } return 0; }"
    crossCheckSourceAndC sampleCleanSubsliceFmx badC sampleCleanSubsliceWitness =
      .invalid (.forbiddenTrapInCBody "f" "fmx_idx_check") := by
  decide

/-- Adversarial witness 2: clean JSON witness + `#define` evasion in `.c` is REJECTED. -/
theorem crossCheck_rejects_c_define_evasion :
    let badC := "#define sneaky fmx_idx_check\n" ++ sampleCleanSubsliceC
    crossCheckSourceAndC sampleCleanSubsliceFmx badC sampleCleanSubsliceWitness =
      .invalid (.forbiddenCDefineAlias "sneaky" "fmx_idx_check") := by
  decide

/-- Adversarial witness 3: clean JSON witness + indirect function pointer call `(*fp)()` in `.c` is REJECTED. -/
theorem crossCheck_rejects_c_indirect_fp_call :
    let badC := "int f(int w, int o, int e) { if (17<=e) { return (*fp)(e); } return 0; }"
    crossCheckSourceAndC sampleCleanSubsliceFmx badC sampleCleanSubsliceWitness =
      .invalid (.indirectFnPtrCall "f") := by
  decide

/-- Adversarial witness 4: clean JSON witness + omitted `@flatten` function in `.fmx` is REJECTED. -/
theorem crossCheck_rejects_omitted_flatten_fn :
    let fmxWithExtra := sampleCleanSubsliceFmx ++ "\n@flatten\nfn g(in p: S) { return 0; }"
    crossCheckSourceAndC fmxWithExtra sampleCleanSubsliceC sampleCleanSubsliceWitness =
      .invalid (.omittedFlattenFnInWitness "g") := by
  decide

/-- Adversarial witness 5: clean JSON witness with `inout` downgraded to `in` is REJECTED. -/
theorem crossCheck_rejects_downgraded_inout_to_in :
    let downgradedWitness : CrossCheckWitness := {
      source := "subslice_downgraded.fmx",
      functions := [{
        name := "f",
        flattenAnnotated := true,
        paramModes := some [.inBorrow, .inBorrow, .byVal],
        expectedGuardCount := some 1,
        expectedDeferCount := some 0,
        expectedReturnCount := some 2
      }]
    }
    crossCheckSourceAndC sampleCleanSubsliceFmx sampleCleanSubsliceC downgradedWitness =
      .invalid (.paramModeMismatch "f" [.inBorrow, .inoutBorrow, .byVal] [.inBorrow, .inBorrow, .byVal]) := by
  decide

/-- Positive witness 2: exact `emit_c23.fmx` preamble macro `#define FMX_LINK_NAME(sym) __asm__(sym)`
alongside a clean `@flatten` function is accepted by `crossCheckSourceAndC`. -/
theorem crossCheck_accepts_fmx_link_name_preamble :
    let cWithPreamble := "#define FMX_LINK_NAME(sym) __asm__(sym)\n" ++ sampleCleanSubsliceC
    crossCheckSourceAndC sampleCleanSubsliceFmx cWithPreamble sampleCleanSubsliceWitness = .ok := by
  decide

/-- Adversarial witness 6: non-whitelisted macro aliasing `__asm__` is REJECTED. -/
theorem crossCheck_rejects_evil_asm_define :
    let badC := "#define EVIL_ASM(sym) __asm__(sym)\n" ++ sampleCleanSubsliceC
    crossCheckSourceAndC sampleCleanSubsliceFmx badC sampleCleanSubsliceWitness =
      .invalid (.forbiddenCDefineAlias "EVIL_ASM" "__asm__") := by
  decide

/-- Adversarial witness 7: `FMX_LINK_NAME` with extra RHS payload tokens is REJECTED. -/
theorem crossCheck_rejects_fmx_link_name_extra_payload :
    let badC := "#define FMX_LINK_NAME(sym) __asm__(sym) + 1\n" ++ sampleCleanSubsliceC
    crossCheckSourceAndC sampleCleanSubsliceFmx badC sampleCleanSubsliceWitness =
      .invalid (.forbiddenCDefineAlias "FMX_LINK_NAME" "__asm__") := by
  decide

/-- Positive witness 3: exact `emit_expr.fmx` hosted `FMX_TRAP` / `FMX_TRAP_MSG` / `FMX_UNREACHABLE`
preamble macros are accepted by `auditCDefines`. -/
theorem crossCheck_accepts_fmx_trap_hosted_preamble :
    let cPreamble :=
      "#define FMX_TRAP(code) do { fprintf(stderr, \"FERMIX TRAP: code %d\\n\", (int)(code)); fflush(stderr); abort(); } while (0)\n" ++
      "#define FMX_TRAP_MSG(code, msg) do { (void)(code); fprintf(stderr, \"%s\\n\", (msg)); fflush(stderr); abort(); } while (0)\n" ++
      "#define FMX_UNREACHABLE() FMX_TRAP(FMX_TRAP_UNREACHABLE)\n"
    auditCDefines ["f"] (lexSource cPreamble) = .ok := by
  decide

/-- Positive witness 4: exact `emit_expr.fmx` freestanding `FMX_TRAP` / `FMX_TRAP_MSG`
preamble macros are accepted by `auditCDefines`. -/
theorem crossCheck_accepts_fmx_trap_freestanding_preamble :
    let cPreamble :=
      "#define FMX_TRAP(code) do { fermix_trap((uint32_t)(code)); for (;;) {} } while (0)\n" ++
      "#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n"
    auditCDefines ["f"] (lexSource cPreamble) = .ok := by
  decide

/-- Adversarial witness 8: invoking `FMX_TRAP` inside an audited `@flatten` C body is REJECTED
by `auditCBody` even when the standard `FMX_TRAP` preamble macro is whitelisted. -/
theorem crossCheck_rejects_fmx_trap_in_flatten_body :
    auditCBody "f" [] (lexSource "if (17<=e) { FMX_TRAP(1); return 1; } return 0;") =
      .invalid (.forbiddenTrapInCBody "f" "FMX_TRAP") := by
  decide

/-- Adversarial witness 9: non-whitelisted macro aliasing `FMX_TRAP` is REJECTED. -/
theorem crossCheck_rejects_evil_trap_define :
    auditCDefines ["f"] (lexSource "#define EVIL_TRAP(c) FMX_TRAP(c)\n") =
      .invalid (.forbiddenCDefineAlias "EVIL_TRAP" "FMX_TRAP") := by
  decide

/-- Positive witness 5: exact `emit_expr_types.fmx` `FMX_MMIO_BARRIER` compiler memory barrier
preamble macro is accepted by `auditCDefines`. -/
theorem crossCheck_accepts_fmx_mmio_barrier_preamble :
    let cPreamble := "#define FMX_MMIO_BARRIER() __asm__ __volatile__(\"\" ::: \"memory\")\n"
    auditCDefines ["f"] (lexSource cPreamble) = .ok := by
  decide

/-- Adversarial witness 10a: `FMX_MMIO_BARRIER` with extra payload is REJECTED. -/
theorem crossCheck_rejects_fmx_mmio_barrier_extra_payload :
    let badC := "#define FMX_MMIO_BARRIER() __asm__ __volatile__(\"\" ::: \"memory\"); fermix_trap(1)\n"
    auditCDefines ["f"] (lexSource badC) =
      .invalid (.forbiddenCDefineAlias "FMX_MMIO_BARRIER" "__asm__") := by
  decide

/-- Positive witness 6: exact `emit_expr_types.fmx` `FMX_DEFINE_VOLATILE_RW` preamble macro
is accepted by `auditCDefineList` (pure kernel `decide`, zero extra axioms). -/
theorem crossCheck_accepts_fmx_define_volatile_rw_preamble :
    let rhs : List Tok :=
      [.sym '(', .ident "TAG", .sym ',', .ident "T", .sym ',', .ident "ALIGN", .sym ')',
       .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "T",
       .ident "fmx_vol_read_", .sym '#', .sym '#', .ident "TAG",
       .sym '(', .ident "const", .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ')',
       .sym '{',
       .ident "T", .ident "v", .sym ';',
       .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
       .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
       .sym '&',
       .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
       .sym '-', .num "1u", .sym ')', .sym ')',
       .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
       .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .ident "v", .sym '=', .sym '*', .sym '(', .ident "const", .ident "volatile",
       .ident "T", .sym '*', .sym ')', .ident "p", .sym ';',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .ident "return", .ident "v", .sym ';',
       .sym '}',
       .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "void",
       .ident "fmx_vol_write_", .sym '#', .sym '#', .ident "TAG",
       .sym '(', .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ',',
       .ident "T", .ident "v", .sym ')',
       .sym '{',
       .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
       .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
       .sym '&',
       .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
       .sym '-', .num "1u", .sym ')', .sym ')',
       .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
       .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .sym '*', .sym '(', .ident "volatile", .ident "T", .sym '*', .sym ')', .ident "p",
       .sym '=', .ident "v", .sym ';',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .sym '}']
    auditCDefineList ["f"] [("FMX_DEFINE_VOLATILE_RW", rhs)] = .ok := by
  decide

/-- Adversarial witness 10b: tampered `FMX_DEFINE_VOLATILE_RW` macro (extra payload / altered trap)
is REJECTED. -/
theorem crossCheck_rejects_fmx_define_volatile_rw_tampered :
    let badRhs : List Tok :=
      [.sym '(', .ident "TAG", .sym ',', .ident "T", .sym ',', .ident "ALIGN", .sym ')',
       .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "T",
       .ident "fmx_vol_read_", .sym '#', .sym '#', .ident "TAG",
       .sym '(', .ident "const", .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ')',
       .sym '{',
       .ident "T", .ident "v", .sym ';',
       .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
       .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
       .sym '&',
       .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
       .sym '-', .num "1u", .sym ')', .sym ')',
       .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
       .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .ident "v", .sym '=', .sym '*', .sym '(', .ident "const", .ident "volatile",
       .ident "T", .sym '*', .sym ')', .ident "p", .sym ';',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .ident "return", .ident "v", .sym ';',
       .sym '}',
       .ident "FMX_MAYBE_UNUSED", .ident "static", .ident "FMX_INLINE", .ident "void",
       .ident "fmx_vol_write_", .sym '#', .sym '#', .ident "TAG",
       .sym '(', .ident "volatile", .ident "void", .sym '*', .ident "p", .sym ',',
       .ident "T", .ident "v", .sym ')',
       .sym '{',
       .ident "if", .sym '(', .ident "FMX_UNLIKELY", .sym '(',
       .sym '(', .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .ident "p", .sym ')',
       .sym '&',
       .sym '(', .sym '(', .ident "uintptr_t", .sym ')', .sym '(', .ident "ALIGN", .sym ')',
       .sym '-', .num "1u", .sym ')', .sym ')',
       .sym '!', .sym '=', .num "0u", .sym ')', .sym ')',
       .sym '{', .ident "FMX_TRAP", .sym '(', .ident "FMX_TRAP_CONTRACT", .sym ')', .sym ';', .sym '}',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .sym '*', .sym '(', .ident "volatile", .ident "T", .sym '*', .sym ')', .ident "p",
       .sym '=', .ident "v", .sym ';',
       .ident "FMX_MMIO_BARRIER", .sym '(', .sym ')', .sym ';',
       .ident "fermix_trap", .sym '(', .num "1", .sym ')', .sym ';',
       .sym '}']
    auditCDefineList ["f"] [("FMX_DEFINE_VOLATILE_RW", badRhs)] =
      .invalid (.forbiddenCDefineAlias "FMX_DEFINE_VOLATILE_RW" "FMX_TRAP") := by
  decide

/-- Adversarial witness 10 (`fermix-formal#26` Bug #8):
`@flatten` function guards only the upper bound (`total_len > pkt.length || total_len > 64`)
while indexing `pkt.data[total_len - 1]`. Even when the compiler witness claims
`topIntervalCount = 0` and C23 elides bounds checks, `crossCheckSourceAndC` REJECTS it. -/
theorem crossCheck_rejects_unguarded_unsigned_sub_index :
    let badFmx :=
      "@flatten\nfn parse_pkt(in pkt: Pkt, total_len: U) {\n" ++
      "if total_len > pkt.length || total_len > 64 { return 0; }\n" ++
      "return pkt.data[total_len - 1];\n}"
    let cOut :=
      "int parse_pkt(int pkt, int total_len) {\n" ++
      "if (total_len > 64) { return 0; }\n" ++
      "return pkt;\n}"
    let w : CrossCheckWitness := {
      source := "bug8_unguarded.fmx",
      functions := [{
        name := "parse_pkt", flattenAnnotated := true,
        paramModes := some [.inBorrow, .byVal],
        topIntervalCount := some 0
      }]
    }
    crossCheckSourceAndC badFmx cOut w =
      .invalid (.unguardedUnsignedSubIndex "parse_pkt" "total_len" 1) := by
  decide

/-- Positive witness 5 (`fermix-formal#26` U3):
adding early-exit lower-bound guard `total_len < 1` dominates `pkt.data[total_len - 1]` -> PASS. -/
theorem crossCheck_accepts_early_exit_guarded_unsigned_sub_index :
    let okFmx :=
      "@flatten\nfn parse_pkt(in pkt: Pkt, total_len: U) {\n" ++
      "if total_len < 1 || total_len > pkt.length || total_len > 64 { return 0; }\n" ++
      "return pkt.data[total_len - 1];\n}"
    let cOut :=
      "int parse_pkt(int pkt, int total_len) {\n" ++
      "if (total_len < 1 || total_len > 64) { return 0; }\n" ++
      "return pkt;\n}"
    let w : CrossCheckWitness := {
      source := "bug8_guarded.fmx",
      functions := [{
        name := "parse_pkt", flattenAnnotated := true,
        paramModes := some [.inBorrow, .byVal],
        topIntervalCount := some 0
      }]
    }
    crossCheckSourceAndC okFmx cOut w = .ok := by
  decide

/-- Positive witness 6 (`fermix-formal#26` U2):
positive branch guard `if total_len >= 1 && total_len <= 64 { return pkt.data[total_len - 1]; }` -> PASS. -/
theorem crossCheck_accepts_positive_branch_guarded_unsigned_sub_index :
    let okFmx :=
      "@flatten\nfn parse_pkt(in pkt: Pkt, total_len: U) {\n" ++
      "if total_len >= 1 && total_len <= 64 { return pkt.data[total_len - 1]; }\n" ++
      "return 0;\n}"
    let cOut :=
      "int parse_pkt(int pkt, int total_len) {\n" ++
      "if (total_len >= 1 && total_len <= 64) { return pkt; }\n" ++
      "return 0;\n}"
    let w : CrossCheckWitness := {
      source := "bug8_branch_guarded.fmx",
      functions := [{
        name := "parse_pkt", flattenAnnotated := true,
        paramModes := some [.inBorrow, .byVal],
        topIntervalCount := some 0
      }]
    }
    crossCheckSourceAndC okFmx cOut w = .ok := by
  decide

/-- Adversarial witness 11 (`fermix-formal#26` U2):
insufficient lower bound (`total_len < 1` only proves `total_len >= 1`, not `>= 2`)
for `pkt.data[total_len - 2]` is REJECTED. -/
theorem crossCheck_rejects_insufficient_lower_bound_unsigned_sub :
    let badFmx :=
      "@flatten\nfn parse_pkt(in pkt: Pkt, total_len: U) {\n" ++
      "if total_len < 1 { return 0; }\n" ++
      "return pkt.data[total_len - 2];\n}"
    let cOut :=
      "int parse_pkt(int pkt, int total_len) {\n" ++
      "if (total_len < 1) { return 0; }\n" ++
      "return pkt;\n}"
    let w : CrossCheckWitness := {
      source := "bug8_insufficient.fmx",
      functions := [{
        name := "parse_pkt", flattenAnnotated := true,
        paramModes := some [.inBorrow, .byVal],
        topIntervalCount := some 0
      }]
    }
    crossCheckSourceAndC badFmx cOut w =
      .invalid (.unguardedUnsignedSubIndex "parse_pkt" "total_len" 2) := by
  decide

section ManifestWitnesses
set_option maxRecDepth 16384

/-- Positive witness (`fermix-formal#97`): manifest-governed cross-checker accepts the
`fermix@62fd733` freestanding `FMX_TRAP` preamble (using `fermix_trap_code`) when supplied with
the matching checksummed `FMX_PREAMBLE_ABI` v1 manifest. -/
theorem crossCheckWithManifest_accepts_fermix_62fd733_preamble :
    let m := mkPreambleAbiManifest "1.0.0-beta.2"
      [ { name := "FMX_LINK_NAME"
        , rhs := [.sym '(', .ident "sym", .sym ')', .ident "__asm__", .sym '(', .ident "sym", .sym ')'] }
      , { name := "FMX_TRAP"
        , rhs := [.sym '(', .ident "code", .sym ')',
                  .ident "do", .sym '{',
                  .ident "fermix_trap_code", .sym '(', .sym '(', .ident "uint32_t", .sym ')',
                  .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
                  .ident "for", .sym '(', .sym ';', .sym ';', .sym ')', .sym '{', .sym '}',
                  .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
      , { name := "FMX_TRAP_MSG"
        , rhs := [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
                  .ident "do", .sym '{',
                  .sym '(', .ident "void", .sym ')', .sym '(', .ident "msg", .sym ')', .sym ';',
                  .ident "FMX_TRAP", .sym '(', .ident "code", .sym ')', .sym ';',
                  .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] } ]
    let cSrc :=
      "#define FMX_LINK_NAME(sym) __asm__(sym)\n" ++
      "#define FMX_TRAP(code) do { fermix_trap_code((uint32_t)(code)); for (;;) {} } while (0)\n" ++
      "#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n" ++
      sampleCleanSubsliceC
    crossCheckSourceAndCWithManifest m sampleCleanSubsliceFmx cSrc sampleCleanSubsliceWitness = .ok := by
  decide

/-- Adversarial witness (`fermix-formal#97`): manifest schema mismatch, version drift, checksum
tampering, and un-manifested macro drift ALL fail closed. -/
theorem crossCheckWithManifest_rejects_drift_witness :
    let entry : PreambleMacroEntry :=
      { name := "FMX_LINK_NAME"
      , rhs := [.sym '(', .ident "sym", .sym ')', .ident "__asm__", .sym '(', .ident "sym", .sym ')'] }
    let okM := mkPreambleAbiManifest "1.0.0-beta.2" [entry]
    let badSchema := { okM with schema := "FMX_PREAMBLE_LEGACY" }
    let badVer := { okM with version := 2 }
    let badCsum := { okM with checksum := "deadbeef" }
    let hostile := mkPreambleAbiManifest "1.0.0-beta.2"
      [{ name := "abort", rhs := [.ident "x"] }]
    let driftedC := "#define FMX_LINK_NAME(sym) __asm__(sym) + 1\n" ++ sampleCleanSubsliceC
    validatePreambleManifest ["f"] badSchema = .invalid (.preambleManifestBadSchema "FMX_PREAMBLE_LEGACY") ∧
    validatePreambleManifest ["f"] badVer = .invalid (.preambleManifestBadVersion 2) ∧
    (match validatePreambleManifest ["f"] badCsum with
     | .invalid (.preambleManifestBadChecksum "deadbeef" _) => true
     | _ => false) = true ∧
    validatePreambleManifest ["f"] hostile = .invalid (.forbiddenCDefine "abort") ∧
    crossCheckSourceAndCWithManifest okM sampleCleanSubsliceFmx driftedC sampleCleanSubsliceWitness =
      .invalid (.forbiddenCDefineAlias "FMX_LINK_NAME" "__asm__") := by
  decide

/-- Adversarial witness (`fermix-formal#97`): even when `FMX_TRAP` and `FMX_TRAP_MSG` are
authorized in a valid checksummed `FMX_PREAMBLE_ABI` manifest, calling `FMX_TRAP`, `FMX_TRAP_MSG`,
or `fermix_trap_code` inside an audited `@flatten` C body is strictly REJECTED. -/
theorem crossCheckWithManifest_rejects_traps_in_body_witness :
    let m := mkPreambleAbiManifest "1.0.0-beta.2"
      [ { name := "FMX_TRAP"
        , rhs := [.sym '(', .ident "code", .sym ')',
                  .ident "do", .sym '{',
                  .ident "fermix_trap_code", .sym '(', .sym '(', .ident "uint32_t", .sym ')',
                  .sym '(', .ident "code", .sym ')', .sym ')', .sym ';',
                  .ident "for", .sym '(', .sym ';', .sym ';', .sym ')', .sym '{', .sym '}',
                  .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] }
      , { name := "FMX_TRAP_MSG"
        , rhs := [.sym '(', .ident "code", .sym ',', .ident "msg", .sym ')',
                  .ident "do", .sym '{',
                  .sym '(', .ident "void", .sym ')', .sym '(', .ident "msg", .sym ')', .sym ';',
                  .ident "FMX_TRAP", .sym '(', .ident "code", .sym ')', .sym ';',
                  .sym '}', .ident "while", .sym '(', .num "0", .sym ')'] } ]
    let pre :=
      "#define FMX_TRAP(code) do { fermix_trap_code((uint32_t)(code)); for (;;) {} } while (0)\n" ++
      "#define FMX_TRAP_MSG(code, msg) do { (void)(msg); FMX_TRAP(code); } while (0)\n"
    let cTrap := pre ++ "int f(int w, int o, int e) { if (17<=e) { FMX_TRAP(1); return 1; } return 0; }"
    let cTrapMsg := pre ++ "int f(int w, int o, int e) { if (17<=e) { FMX_TRAP_MSG(1, \"x\"); return 1; } return 0; }"
    let cTrapCode := pre ++ "int f(int w, int o, int e) { if (17<=e) { fermix_trap_code(1); return 1; } return 0; }"
    crossCheckSourceAndCWithManifest m sampleCleanSubsliceFmx cTrap sampleCleanSubsliceWitness =
      .invalid (.forbiddenTrapInCBody "f" "FMX_TRAP") ∧
    crossCheckSourceAndCWithManifest m sampleCleanSubsliceFmx cTrapMsg sampleCleanSubsliceWitness =
      .invalid (.forbiddenTrapInCBody "f" "FMX_TRAP_MSG") ∧
    crossCheckSourceAndCWithManifest m sampleCleanSubsliceFmx cTrapCode sampleCleanSubsliceWitness =
      .invalid (.forbiddenTrapInCBody "f" "fermix_trap_code") := by
  decide

end ManifestWitnesses

end KernelWitnesses

end FermixFormal.SourceCrossCheck
