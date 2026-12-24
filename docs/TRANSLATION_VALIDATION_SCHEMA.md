# Fermix Translation Validation JSON Witness Schema (`fmx-tv-v1`, `fmx-tv-v2` & `fmx-tv-v3`)

> **Note / 说明** *(last synced at commit `432453f` / 最后同步基线：`432453f`)*: The implementation covered by this document is evolving rapidly; the source code in this repository is the source of truth.  
> 文件涉及的相关代码正在快速演化中，一切以仓库内的实际代码为准。

This document specifies the deterministic JSON witness formats consumed by the executable Lean 4 translation validator CLI (`lake exe fmx-tv`, implemented in `TvCli.lean` on top of the pure-kernel soundness core in `FermixFormal/TranslationValidator.lean`).

`fermix1` (`Refs fermix-lang/fermix#106`) serializes surface IR and compiler-lowered core IR directly to these schemas and invokes `lake exe fmx-tv --check <witness.json>` to obtain a machine-checked semantic equivalence verdict:

- **`fmx-tv-v1`** (Phase 2): `defer` / `errdefer` / `@builtin` / `sinkReinit` lowering (`FermixFormal.VerifiedLowering`).
- **`fmx-tv-v2`** (Phase 3b+):
  - `kind: "drop"` — automatic `_fmx_drop_<x>` drop-flag lowering (`FermixFormal.VerifiedDropBceLowering`).
  - `kind: "bce"` — interval-guarded bounds-check elimination (`FermixFormal.VerifiedDropBceLowering`).
  - `kind: "cursor-bce"` — dynamic cursor-guard BCE & fixed-width LE/wildcopy intrinsics (`FermixFormal.DynamicCursorBce`).
- **`fmx-tv-v3`** (Waves 5–11): whole-function abstract interpretation and validation witnesses:
  - `kind: "cfg"` — basic-block CFG move/init dataflow (`FermixFormal.CfgDataflow`).
  - `kind: "core-ir"` — whole-function Surface HIR → Core-IR lowering (`FermixFormal.CoreIrLowering`).
  - `kind: "c23-refinement"` — Core-IR → restricted C23 refinement and UB-freedom (`FermixFormal.C23Refinement`).
  - `kind: "flatten-audit"` — zero-cost `@flatten` audit (`FermixFormal.FlattenAudit`).
  - `kind: "borrow-slice"` — explicit `in` borrow, `Slice` MVS and `@flatten` parameter ABI (`FermixFormal.BorrowSlice`).
  - `kind: "source-cross-check"` — independent `.fmx` / `.c` source cross-check (`FermixFormal.SourceCrossCheck`).
- **Draft CLI kinds (Lean 4 modules landed, `TvCli.lean` decoders not yet implemented):** `kind: "backend-tv"` (schema `fmx-tv-backend-v1`; Lean module `FermixFormal/BackendTV.lean`), `kind: "fcore-v2"` (`FermixFormal/FCoreV2.lean` & companions), and `kind: "simd-vec"` (`FermixFormal/SimdVec.lean`, `FermixFormal/SimdPow2TailEquiv.lean`) — see the draft CLI sections below.

---

## `fmx-tv-v1` — Defer / `errdefer` / `@builtin` / `sinkReinit` Witness

### Top-Level Witness Object (`fmx-tv-v1`)

```json
{
  "schema": "fmx-tv-v1",
  "name": "defer_inline_print",
  "surface": { "...": "SurfStmt" },
  "lowered": { "...": "CoreStmt" }
}
```

| Field | Type | Required | Description |
| :--- | :--- | :--- | :--- |
| `schema` | `string` | Yes | Must be verbatim `"fmx-tv-v1"`. |
| `name` | `string` | No | Human-readable witness or function identifier (defaults to `"<unnamed>"`). |
| `surface` | `SurfStmt` | Yes | Closed-inductive Surface IR AST (`FermixFormal.VerifiedLowering.SurfStmt`). |
| `lowered` | `CoreStmt` | Yes | Defer-free Core IR AST (`FermixFormal.VerifiedLowering.CoreStmt`). |

### `SurfStmt` Node Encoding (14 Constructors)

Every node is a JSON object with an `"op"` string discriminator matching the exact Lean 4 constructor name in `FermixFormal/VerifiedLowering.lean`:

| `"op"` | Fields | Lean 4 Constructor |
| :--- | :--- | :--- |
| `"skip"` | _(none)_ | `SurfStmt.skip` |
| `"builtinPrint"` | `"val": int` | `SurfStmt.builtinPrint val` |
| `"builtinAssert"` | `"cond": bool` | `SurfStmt.builtinAssert cond` |
| `"builtinPanic"` | `"code": int` | `SurfStmt.builtinPanic code` |
| `"call"` | `"fnId": nat` | `SurfStmt.call fnId` |
| `"assign"` | `"varId": nat`, `"val": int` | `SurfStmt.assign varId val` |
| `"sinkReinit"` | `"varId": nat`, `"val": int` | `SurfStmt.sinkReinit varId val` |
| `"seq"` | `"s1": SurfStmt`, `"s2": SurfStmt` | `SurfStmt.seq s1 s2` |
| `"block"` | `"body": SurfStmt` | `SurfStmt.block body` |
| `"ifThenElse"` | `"cond": bool`, `"tBranch": SurfStmt`, `"fBranch": SurfStmt` | `SurfStmt.ifThenElse cond tBranch fBranch` |
| `"retOk"` | `"val": int` | `SurfStmt.retOk val` |
| `"retErr"` | `"errCode": int` | `SurfStmt.retErr errCode` |
| `"defer"` | `"body": SurfStmt` | `SurfStmt.defer body` |
| `"errdefer"` | `"body": SurfStmt` | `SurfStmt.errdefer body` |

### `CoreStmt` Node Encoding (11 Constructors — Structurally Defer-Free)

`CoreStmt` supports the same node encodings **except** `"block"`, `"defer"`, and `"errdefer"`, which are rejected by the decoder because lowered Core IR must be structurally defer-free:

- Allowed `"op"` values: `"skip"`, `"builtinPrint"`, `"builtinAssert"`, `"builtinPanic"`, `"call"`, `"assign"`, `"sinkReinit"`, `"seq"`, `"ifThenElse"`, `"retOk"`, `"retErr"`.
- Disallowed `"op"` values: `"block"`, `"defer"`, `"errdefer"` (exit code `2` with schema decode error).

---

## `fmx-tv-v2` — Drop-Flag (`kind: "drop"`), Interval-Guarded BCE (`kind: "bce"`), & Dynamic Cursor-Guard BCE (`kind: "cursor-bce"`) Witnesses

### Top-Level Witness Object (`fmx-tv-v2`)

```json
{
  "schema": "fmx-tv-v2",
  "kind": "drop | bce",
  "name": "witness_name",
  "surface": { "...": "DropSurfStmt | BceSurfStmt" },
  "lowered": { "...": "DropCoreStmt | BceCoreStmt" }
}
```

| Field | Type | Required | Description |
| :--- | :--- | :--- | :--- |
| `schema` | `string` | Yes | Must be verbatim `"fmx-tv-v2"`. |
| `kind` | `string` | Yes | Must be `"drop"`, `"bce"`, or `"cursor-bce"`. |
| `name` | `string` | No | Human-readable witness or function identifier (defaults to `"<unnamed>"`). |
| `surface` | `DropSurfStmt` / `BceSurfStmt` | Yes | Ownership-tracked or checked Surface IR AST (`FermixFormal/VerifiedDropBceLowering.lean`). |
| `lowered` | `DropCoreStmt` / `BceCoreStmt` | Yes | Lowered drop-flag or BCE Core IR AST (`FermixFormal/VerifiedDropBceLowering.lean`). |

### `kind: "drop"` — `DropSurfStmt` & `DropCoreStmt` Encoding

#### `DropSurfStmt` Ops

| `"op"` | Fields | Lean 4 Constructor |
| :--- | :--- | :--- |
| `"nop"` _(or `"skip"`)_ | _(none)_ | `DropSurfStmt.skip` |
| `"varDecl"` | `"varId": nat` | `DropSurfStmt.varDecl varId` |
| `"sinkMove"` | `"varId": nat` | `DropSurfStmt.sinkMove varId` |
| `"overwrite"` | `"varId": nat` | `DropSurfStmt.overwrite varId` |
| `"seq"` | `"s1": DropSurfStmt`, `"s2": DropSurfStmt` | `DropSurfStmt.seq s1 s2` |
| `"branch"` | `"cond": bool`, `"t": DropSurfStmt`, `"e": DropSurfStmt` | `DropSurfStmt.branch cond t e` |

Core-only ops (`"flagSet"`, `"flagClear"`, `"ifFlagDrop"`) are rejected in `surface` with exit code `2`.

#### `DropCoreStmt` Ops

| `"op"` | Fields | Lean 4 Constructor |
| :--- | :--- | :--- |
| `"nop"` _(or `"skip"`)_ | _(none)_ | `DropCoreStmt.skip` |
| `"flagSet"` | `"varId": nat` | `DropCoreStmt.flagSet varId` |
| `"flagClear"` | `"varId": nat` | `DropCoreStmt.flagClear varId` |
| `"ifFlagDrop"` | `"varId": nat` | `DropCoreStmt.ifFlagDrop varId` |
| `"seq"` | `"s1": DropCoreStmt`, `"s2": DropCoreStmt` | `DropCoreStmt.seq s1 s2` |
| `"branch"` | `"cond": bool`, `"t": DropCoreStmt`, `"e": DropCoreStmt` | `DropCoreStmt.branch cond t e` |

Surface-only ops (`"varDecl"`, `"sinkMove"`, `"overwrite"`) are rejected in `lowered` with exit code `2`.

### `kind: "bce"` — `BceSurfStmt` & `BceCoreStmt` Encoding

#### `BceSurfStmt` Ops

| `"op"` | Fields | Lean 4 Constructor |
| :--- | :--- | :--- |
| `"nop"` _(or `"skip"`)_ | _(none)_ | `BceSurfStmt.skip` |
| `"checkedIdx"` | `"idx": nat`, `"len": nat` | `BceSurfStmt.checkedIdx idx len` |
| `"guardedLoop"` | `"bound": nat`, `"len": nat` | `BceSurfStmt.ifBoundLeLen bound len (.checkedLoop bound len)` |
| `"checkedLoop"` | `"bound": nat`, `"len": nat` | `BceSurfStmt.checkedLoop bound len` |
| `"ifBoundLeLen"` | `"bound": nat`, `"len": nat`, `"body": BceSurfStmt` | `BceSurfStmt.ifBoundLeLen bound len body` |
| `"seq"` | `"s1": BceSurfStmt`, `"s2": BceSurfStmt` | `BceSurfStmt.seq s1 s2` |

Core-only ops (`"uncheckedIdx"`, `"uncheckedLoop"`, `"guardedUncheckedLoop"`) are rejected in `surface` with exit code `2`.

#### `BceCoreStmt` Ops

| `"op"` | Fields | Lean 4 Constructor |
| :--- | :--- | :--- |
| `"nop"` _(or `"skip"`)_ | _(none)_ | `BceCoreStmt.skip` |
| `"checkedIdx"` | `"idx": nat`, `"len": nat` | `BceCoreStmt.checkedIdx idx len` |
| `"uncheckedIdx"` | `"idx": nat` | `BceCoreStmt.uncheckedIdx idx` |
| `"guardedUncheckedLoop"` | `"bound": nat`, `"len": nat` | `BceCoreStmt.ifBoundLeLen bound len (.uncheckedLoop bound)` |
| `"checkedLoop"` | `"bound": nat`, `"len": nat` | `BceCoreStmt.checkedLoop bound len` |
| `"uncheckedLoop"` | `"bound": nat` | `BceCoreStmt.uncheckedLoop bound` |
| `"ifBoundLeLen"` | `"bound": nat`, `"len": nat`, `"body": BceCoreStmt` | `BceCoreStmt.ifBoundLeLen bound len body` |
| `"seq"` | `"s1": BceCoreStmt`, `"s2": BceCoreStmt` | `BceCoreStmt.seq s1 s2` |

Surface-only op `"guardedLoop"` is rejected in `lowered` with exit code `2`.


### `kind: "cursor-bce"` — Dynamic Cursor-Guard BCE & Fixed-Width Intrinsics (`fermix#102`)

Instead of `surface` / `lowered` ASTs, `kind: "cursor-bce"` carries a dominating cursor guard `{ pos, margin, len }` and a list of cursor accesses `{ op, offset, width, elided }`:

```json
{
  "schema": "fmx-tv-v2",
  "kind": "cursor-bce",
  "name": "lz4_hot_loop_cursor_bce",
  "guard": { "pos": 0, "margin": 16, "len": 64 },
  "accesses": [
    { "op": "idx", "offset": 0, "width": 1, "elided": true },
    { "op": "load_u16_le", "offset": 2, "width": 2, "elided": true },
    { "op": "load_u32_le", "offset": 4, "width": 4, "elided": true },
    { "op": "load_u64_le", "offset": 8, "width": 8, "elided": true },
    { "op": "copy_8", "offset": 0, "width": 8, "elided": true },
    { "op": "copy_16", "offset": 0, "width": 16, "elided": true }
  ]
}
```

#### Supported `op` Values & Required Widths

| `"op"` | Required `"width"` | Lean 4 Constructor (`CursorAccessOp`) |
| :--- | :--- | :--- |
| `"idx"` | `1` | `CursorAccessOp.idx` |
| `"load_u16_le"` | `2` | `CursorAccessOp.loadU16Le` |
| `"load_u32_le"` | `4` | `CursorAccessOp.loadU32Le` |
| `"load_u64_le"` | `8` | `CursorAccessOp.loadU64Le` |
| `"copy_8"` | `8` | `CursorAccessOp.copy8` |
| `"copy_16"` | `16` | `CursorAccessOp.copy16` |

#### Validation Rule (`validateCursorBceWitness`)

An entry `{ op, offset, width, elided }` is valid under `guard = { pos, margin, len }` iff:
1. `width` equals the required width of `op`, AND
2. If `elided = true`, then `pos + margin <= len` (`CursorGuard pos margin len`) AND `offset + width <= margin` — which by `validateCursorBceWitness_sound` (`FermixFormal/DynamicCursorBce.lean`) guarantees `pos + offset + j < len` for every accessed byte `j < width`.
3. If `elided = false`, the access retains a runtime bounds check and is always safe (provided `width` matches `op`).

Unknown `"op"` strings or missing fields fail decoding with exit code `2`.

---


## CLI Interface & Verdict JSON Output

### Commands

```bash
# Run built-in positive and negative validation tests (v1 + v2)
lake exe fmx-tv --self-test

# Validate an external JSON witness file (fmx-tv-v1 or fmx-tv-v2)
lake exe fmx-tv --check path/to/witness.json
```

### Exit Codes (`--check`)

| Exit Code | Meaning |
| :--- | :--- |
| `0` | `PASS` — kernel validator returned `.ok` (`validateWitness`, `validateDropWitness`, `validateBceWitness`, or `validateCursorBceWitness`). |
| `1` | `FAIL` — kernel validator returned `.mismatch expected actual` or `.invalid failure` (semantic divergence or unsound BCE elision detected). |
| `2` | I/O, JSON syntax, or `fmx-tv-v1` / `fmx-tv-v2` schema decode error. |

### `fmx-tv-v1` `PASS` Verdict Example

```json
{
  "status": "PASS",
  "schema": "fmx-tv-v1",
  "result": {
    "trace": [
      {"val": 1, "event": "print"},
      {"val": 42, "event": "print"}
    ],
    "outcome": {"val": 0, "kind": "retOk"}
  },
  "name": "defer_inline_print"
}
```

### `fmx-tv-v2` (`kind: "drop"`) Witness & `PASS` Verdict Example

```json
{
  "schema": "fmx-tv-v2",
  "kind": "drop",
  "name": "cond_move_taken",
  "surface": {
    "op": "seq",
    "s1": { "op": "varDecl", "varId": 0 },
    "s2": {
      "op": "branch",
      "cond": true,
      "t": { "op": "sinkMove", "varId": 0 },
      "e": { "op": "nop" }
    }
  },
  "lowered": {
    "op": "seq",
    "s1": {
      "op": "seq",
      "s1": { "op": "flagSet", "varId": 0 },
      "s2": {
        "op": "branch",
        "cond": true,
        "t": { "op": "flagClear", "varId": 0 },
        "e": { "op": "nop" }
      }
    },
    "s2": { "op": "ifFlagDrop", "varId": 0 }
  }
}
```

### `fmx-tv-v2` (`kind: "bce"`) Witness & `FAIL` Verdict Example (Unguarded OOB `bound = 4`, `len = 3`)

```json
{
  "schema": "fmx-tv-v2",
  "kind": "bce",
  "name": "unguarded_oob_loop",
  "surface": { "op": "checkedLoop", "bound": 4, "len": 3 },
  "lowered": { "op": "uncheckedLoop", "bound": 4 }
}
```

Produces exit code `1`:

```json
{
  "status": "FAIL",
  "schema": "fmx-tv-v2",
  "name": "unguarded_oob_loop",
  "kind": "bce",
  "expected": {
    "trace": [
      {"idx": 0, "event": "access"},
      {"idx": 1, "event": "access"},
      {"idx": 2, "event": "access"}
    ],
    "outcome": {"len": 3, "kind": "oobTrap", "idx": 3}
  },
  "actual": {
    "trace": [
      {"idx": 0, "event": "access"},
      {"idx": 1, "event": "access"},
      {"idx": 2, "event": "access"},
      {"idx": 3, "event": "access"}
    ],
    "outcome": {"kind": "ok"}
  }
}
```

### `fmx-tv-v2` (`kind: "cursor-bce"`) `FAIL` Verdict Example (Elided OOB `@load_u64_le`)

```json
{
  "status": "FAIL",
  "schema": "fmx-tv-v2",
  "name": "oob_load_u64_le",
  "kind": "cursor-bce",
  "guard": { "pos": 0, "margin": 16, "len": 64 },
  "failure": {
    "width": 8,
    "reason": "offsetOutOfMargin",
    "offset": 10,
    "margin": 16,
    "index": 0
  }
}
```

---

## `fmx-tv-v3` — CFG Abstract Interpretation (`kind: "cfg"`) & Whole-Function Core-IR (`kind: "core-ir"`) (`fermix#113`)

### `kind: "cfg"` — Basic-Block CFG Dataflow Witness (`FermixFormal/CfgDataflow.lean`)

Validates basic-block move (`MoveLat`: `0=Unreached`, `1=Owned`, `2=Moved`, `3=MaybeMoved`, join = bitwise OR) and uninitialized-buffer (`InitLat`: `0=Unreached`, `1=Uninit`, `2=MaybeInit`, `3=Init`) post-fixpoint invariants:
- Non-empty `functions` and `blocks`; `entry` block exists and `reachable == true`.
- Reachability closure along live edges (`terminator` not `"return"` or `"unreachable"`).
- `moveIn`/`moveOut`/`initIn`/`initOut` lengths match `symbols.length`.
- Local transfer soundness on every reachable block (`decl`, `move`, `assign`, `use`, `buf_fill`, `buf_read`) producing `(moveOut', initOut') ⊑ (moveOut, initOut)`.
- Fixpoint edge soundness (`moveOut[u] ⊑ moveIn[v]`, `initOut[u] ⊑ initIn[v]`) on every live edge `u → v`.

### `kind: "core-ir"` — Whole-Function Surface HIR → Core-IR Witness (`FermixFormal/CoreIrLowering.lean`)

Validates whole-function lowering passes (`match_enum`, `try_catch`, `closure_env`, `monomorph`, `anf_seq`):
- Non-empty `functions`, non-empty `name` and `mangledName`, and `surfaceOpCount > 0 → coreOpCount > 0`.
- `match_enum`: `variantCount > 0`, `exhaustive == true`, and (`coveredVariants >= variantCount` or `hasWildcard == true`).
- `try_catch`: `errDefersRunBeforeReturn == true` and `fallibleCalls <= catchHandlers + errPropagations`.
- `closure_env`: `escaping == false`, non-empty `closureName`, and `envStructFields == capturedSyms.length`.
- `monomorph`: non-empty `templateName`/`typeArgs`/`instanceName`, non-decreasing `topoOrderIndex`, and no conflicting duplicate `instanceName` with different `(templateName, typeArgs)`.
- `anf_seq`: `evalOrder == "left-to-right"` and `bindingCount >= 1` (`{"pass":"anf_seq","evalOrder":"left-to-right","bindingCount":<int>}`).

### `kind: "c23-refinement"` — Core-IR → Restricted C23 Refinement & UB-Freedom Witness (`FermixFormal/C23Refinement.lean`)

Validates Core-IR → restricted C23 subset lowering invariants (`-std=c23`, `-fwrapv`, alignment-free fixed-width `memcpy`, bounds-guarded accesses, and non-escaping initialized stack frames):
- `compilerFlags` contains both `"-std=c23"` and `"-fwrapv"`.
- `functions` is non-empty.
- Every function has non-empty `name`, `wrapvEnabled == true`, and all four UB counters (`rawUnalignedDerefCount`, `signedOverflowUbCount`, `uninitReadCount`, `danglingEscapeCount`) equal to `0`.
- Every `stackFrame` has non-empty `slot`, `sizeBytes > 0`, `alignBytes ∈ {1, 2, 4, 8, 16}`, `initBeforeRead == true`, and `escapesFrame == false`.
- Every op in `ops` satisfies `C23StepSafe`:
  - `arith_wrapv`: `signedWrapDefined == true`, non-empty `coreOp` and `c23Expr`.
  - `memcpy_fixed`: `widthBytes ∈ {1, 2, 4, 8, 16}`, `alignedRequired == false`, `boundsGuarded == true`, `nonOverlapping == true`.
  - `bounds_access`: `checkedOrElided == true` and `oobTraps == true`.
  - `stack_read`: `initialized == true` and `slot` exists in `stackFrames` with `initBeforeRead == true`.

### `kind: "flatten-audit"` — Zero-Cost Abstraction Formal Audit Witness (`FermixFormal/FlattenAudit.lean`, `fermix#120` Z1)

Validates `@flatten` zero-cost abstraction non-blocking invariants across the escape join-semilattice (`NoEscape < ArgEscape < GlobalEscape`) and all five structural LLVM/C23 optimization conditions:
- `functions` is non-empty, and at least one function has `flattenAnnotated == true`.
- `escapeMax` and every symbol's `escape` must be one of `"NoEscape"`, `"ArgEscape"`, `"GlobalEscape"`.
- For every function with `flattenAnnotated == true`:
  1. `name` is non-empty.
  2. **No Address Escape (SROA)**: `escapeMax == "NoEscape"` and every symbol in `symbols` has `escape == "NoEscape"`.
  3. **No Pointer Aliasing Entanglement (Vectorization/LICM)**: `aliasingDisjoint == true`.
  4. **No Unresolved Indirect Calls (Inlining/IPA)**: `indirectCallCount == 0`.
  5. **No Top Wraparound Interval (SCEV)**: `topIntervalCount == 0`.
  6. **No Implicit Effect Barriers & Zero Residual Asserts**: `effectMask == 0` (`CORE_EFF_NONE`) and `residualAssertCount == 0`.
- Functions with `flattenAnnotated == false` are permitted without failing the audit as long as their escape strings are valid.

```json
{
  "schema": "fmx-tv-v3",
  "kind": "flatten-audit",
  "source": "examples/flatten_ok.fmx",
  "functions": [
    {
      "name": "dot_product",
      "flattenAnnotated": true,
      "escapeMax": "NoEscape",
      "aliasingDisjoint": true,
      "indirectCallCount": 0,
      "topIntervalCount": 0,
      "residualAssertCount": 0,
      "effectMask": 0,
      "symbols": [
        {"name": "x", "escape": "NoEscape"}
      ]
    }
  ]
}
```

### `kind: "borrow-slice"` — Explicit `in` Borrow, Non-Escaping `Slice`, and `@flatten` Parameter ABI Witness (`FermixFormal/BorrowSlice.lean`, `fermix#124` A1/A2)

Validates explicit `in` borrow immutability, MVS shared-read / exclusive-write call-site aliasing, non-escaping `Slice` views, and `@flatten` `byVal` parameter size caps (`validateBorrowSliceWitness` / `validateBorrowSliceWitness_sound`):
- `functions` is non-empty, and every function has a non-empty `name`.
- **Parameters (`params`)**:
  - `name` is non-empty, and `mode` is one of `"byVal"`, `"in"` (or `"inBorrow"`), `"inout"` (or `"inoutBorrow"`).
  - Every `in` parameter satisfies `mutated == false` (`mutatedInParam` failure otherwise).
  - In every function with `flattenAnnotated == true`, every `byVal` parameter satisfies `sizeBytes <= 64` (`flattenLargeByVal` failure otherwise). Non-`@flatten` functions may pass larger `byVal` parameters.
- **Call Sites (`callSites`)**:
  - `callee` is non-empty; each argument `{ root, mode }` uses `"byVal"`, `"in"`, `"inout"`, `"readSlice"`, or `"mutSlice"`.
  - Every distinct pair of arguments satisfies MVS pairwise compatibility (`mvsCallValid`): `in × in` and `in × readSlice` shared reads on the same root pass, while `inout × in`, `inout × inout`, `mutSlice × readSlice`, and `mutSlice × mutSlice` on the same root are rejected (`aliasingConflict`).
- **Slice Views (`slices`)**:
  - `name` is non-empty, `kind` is `"readSlice"` (or `"read"`) or `"mutSlice"` (or `"mut"`), and `escapesScope == false` (`escapingSliceView` failure otherwise).

```json
{
  "schema": "fmx-tv-v3",
  "kind": "borrow-slice",
  "source": "examples/borrow_slice_ok.fmx",
  "functions": [
    {
      "name": "hot_dot",
      "flattenAnnotated": true,
      "params": [
        {"name": "a", "mode": "in", "sizeBytes": 256, "mutated": false},
        {"name": "b", "mode": "in", "sizeBytes": 256, "mutated": false},
        {"name": "n", "mode": "byVal", "sizeBytes": 8, "mutated": false}
      ],
      "callSites": [
        {
          "callee": "sum_pair",
          "args": [
            {"root": 0, "mode": "in"},
            {"root": 0, "mode": "in"}
          ]
        }
      ],
      "slices": [
        {"name": "win", "root": 0, "kind": "readSlice", "escapesScope": false}
      ]
    }
  ]
}
```

### `kind: "source-cross-check"` — Independent `.fmx`/`.c` Source Cross-Checker (`FermixFormal/SourceCrossCheck.lean`, Wave 11)

This `fmx-tv-v3` witness drives the independent source cross-checker (implemented in
[FermixFormal/SourceCrossCheck.lean](../FermixFormal/SourceCrossCheck.lean) and decoded in
[TvCli.lean](../TvCli.lean)). Instead of trusting compiler-emitted IR, it is checked against the raw
`.fmx` source (`--source`) and emitted `.c` output (`--c-out`).

#### Top-Level Fields (`kind: "source-cross-check"`)

| Field | Type | Required | Description |
| :--- | :--- | :--- | :--- |
| `schema` | `string` | Yes | Must be verbatim `"fmx-tv-v3"`. |
| `kind` | `string` | Yes | Must be verbatim `"source-cross-check"`. |
| `source` | `string` | No | Provenance label (decoder defaults to `"<unknown>"`). |
| `allowedCallees` | `array<string>` | No | Whitelist of raw/FFI callees permitted inside audited `@flatten` C bodies (defaults to `[]`). |
| `functions` | `array<WitnessFnSpec>` | Yes | Function summary list (schema requires an array; an empty list fails validation with `noFlattenFunctionsInWitness`). |

#### `WitnessFnSpec` Fields

| Field | Type | Required | Description |
| :--- | :--- | :--- | :--- |
| `name` | `string` | Yes | Non-empty function name; must bijectively match top-level `@flatten` functions in `.fmx`. |
| `flattenAnnotated` | `boolean` | Yes | Whether this function is `@flatten`-annotated; only entries with `true` join the bijection. |
| `paramModes` | `array<string>` | No | Optional expected parameter modes; when present, canonical values `"byVal"`, `"in"`, `"inout"` (aliases `"inBorrow"` / `"inoutBorrow"` also decode) must match the `.fmx` signature in order. |
| `guardCount` | `integer >= 0` | No | Optional expected control-flow guard skeleton count. |
| `deferCount` | `integer >= 0` | No | Optional expected `defer`/`errdefer` count. |
| `returnCount` | `integer >= 0` | No | Optional expected return-path count. |
| `topIntervalCount` | `integer >= 0` | No | Optional expected count of top-widened intervals (`0` for guarded dynamic sub-slices). |

#### Validation Rules (`crossCheckSourceAndC`)

1. **`.fmx` `@flatten` bijection**: every top-level `@flatten` function in `.fmx` must appear in
   `functions` with `flattenAnnotated == true`, and vice versa (`omittedFlattenFnInWitness` /
   `phantomFlattenFnInWitness`); parameter mode lists must match when `paramModes` is supplied
   (`paramModeMismatch`).
2. **Comment/string-stripped C audit**: `#define` redefinitions or aliases of trap/asm/audited names
   are rejected (`forbiddenCDefine`, `forbiddenCDefineAlias`); the legacy built-in path whitelists
   only the exact `FMX_LINK_NAME(sym)`, `FMX_MMIO_BARRIER()`, `FMX_DEFINE_VOLATILE_RW(TAG, T, ALIGN)`,
   and `FMX_TRAP`/`FMX_TRAP_MSG`/`FMX_UNREACHABLE` macros, while the fail-closed manifest consumer
   (`crossCheckSourceAndCWithManifest` / `--preamble-manifest <manifest.json>`) validates a
   versioned, FNV-1a-32-checksummed `FMX_PREAMBLE_ABI` v1 manifest (rejecting schema, version, ABI,
   checksum, or macro drift and forbidding hostile entries such as `abort`, `fermix_trap`,
   `fermix_trap_code`, or audited `@flatten` function names). Upstream `fermix@62fd733` emits
   freestanding `FMX_TRAP` using `fermix_trap_code` (`bootstrap/stage1/src/emit_expr_types.fmx`)
   and does not yet emit a standalone `FMX_PREAMBLE_ABI` manifest artifact; `tools/seam1_and_preamble.py`
   and `fermix62fd733PreambleManifest` pin the consumer-side reference snapshot. Inline `asm`, `goto`,
   indirect function-pointer calls, `fmx_idx_check`, `fermix_trap`, `fermix_trap_code`, `abort`,
   `__builtin_trap`, `FMX_TRAP`, `FMX_TRAP_MSG`, and undeclared raw/FFI calls inside `@flatten` C
   bodies fail with the corresponding `forbiddenAsmInCBody`, `forbiddenGotoInCBody`,
   `indirectFnPtrCall`, `forbiddenTrapInCBody`, or `undeclaredRawFfiCall` reason.
3. **Skeleton alignment**: `.fmx` guard/`defer`/return skeletons must match `.c` and optional expected
   counts (`guardSkeletonMismatch`, `deferSkeletonMismatch`, `returnSkeletonMismatch`).
4. **Unsigned subtraction lower-bound guard**: inside `@flatten` functions, `arr[x - k]` requires a
   dominating lower-bound guard such as `x >= k` or `x < k` early-exit (`unguardedUnsignedSubIndex`).

#### CLI Invocation

```bash
lake exe fmx-tv --source path/to/input.fmx --c-out path/to/output.c [--preamble-manifest path/to/manifest.json] path/to/witness.json
```

`--source` and `--c-out` are both mandatory for this kind (supplying only one exits `2`; invoking
`--check witness.json` without them also exits `2` with an explanatory error).

#### `PASS` Verdict Example

```json
{
  "schema": "fmx-tv-v3",
  "kind": "source-cross-check",
  "source": "examples/subslice_ok.fmx",
  "cOut": "out/subslice_ok.c",
  "functionCount": 1,
  "status": "PASS"
}
```

#### Witness Example

```json
{
  "schema": "fmx-tv-v3",
  "kind": "source-cross-check",
  "source": "examples/subslice_ok.fmx",
  "allowedCallees": ["memcpy"],
  "functions": [
    {
      "name": "parse_wire",
      "flattenAnnotated": true,
      "paramModes": ["in", "inout", "byVal"],
      "guardCount": 1,
      "deferCount": 0,
      "returnCount": 2,
      "topIntervalCount": 0
    }
  ]
}
```

#### `FAIL` Verdict Example

```json
{
  "schema": "fmx-tv-v3",
  "kind": "source-cross-check",
  "source": "examples/tampered.fmx",
  "cOut": "out/tampered.c",
  "functionCount": 1,
  "status": "FAIL",
  "failure": {
    "reason": "forbiddenTrapInCBody",
    "function": "parse_wire",
    "ident": "fmx_idx_check"
  }
}
```

---

## Draft CLI Witness Kinds for `fermix#121` / `fermix#167` (`TvCli.lean` NOT YET IMPLEMENTED)

> **DRAFT CLI STATUS:** The corresponding Lean 4 formalizations and `#print axioms` entries have
> landed (`FermixFormal/BackendTV.lean`, `FermixFormal/FCoreV2.lean` & companions,
> `FermixFormal/SimdVec.lean`, `FermixFormal/SimdPow2TailEquiv.lean`), but the `kind` decoders below
> and [schemas/fmx-tv-backend-v1.schema.json](../schemas/fmx-tv-backend-v1.schema.json) are **not**
> yet accepted by `lake exe fmx-tv` (`TvCli.lean`).

### Draft `kind: "backend-tv"` (`fermix#121`, schema `fmx-tv-backend-v1`)

Planned witness schema for native backend translation validation over a `BitVec 64` word model and
an explicit stack-frame model:

```json
{
  "schema": "fmx-tv-backend-v1",
  "kind": "backend-tv",
  "name": "add64_frame",
  "functions": [
    {
      "name": "add64",
      "wordBits": 64,
      "frame": {
        "maxStackBytes": 16,
        "slots": [
          {"slot": "arg0", "widthBits": 64, "offsetBytes": 0, "aligned": true}
        ]
      },
      "instructions": [
        {"op": "load64", "dst": "r0", "slot": "arg0"},
        {"op": "add_wrapv", "dst": "r0", "lhs": "r0", "rhs": "r1"},
        {"op": "ret", "value": "r0"}
      ]
    }
  ]
}
```

Draft field rules: `wordBits` must be `64`; every stack slot needs a non-empty `slot`, `widthBits == 64`,
non-negative `offsetBytes` aligned to 8, and `aligned == true`; `frame.maxStackBytes` must be at least
the end offset of every slot; instructions use the op set `load64`, `store64`, `add_wrapv`, `sub_wrapv`,
`mul_wrapv`, `br_if`, `call`, `ret`, `trap`.

### Draft `kind: "fcore-v2"` (`fermix#167`)

Planned witness for F-Core v2 four-table well-formedness (type, function, symbol, and CFG/layout
tables):

```json
{
  "schema": "fmx-tv-v3",
  "kind": "fcore-v2",
  "source": "planned/four_tables.fmx",
  "tables": {
    "types": [{"id": 0, "name": "u64", "kind": "int", "widthBits": 64}],
    "functions": [{"id": 0, "name": "f", "typeId": 0}],
    "symbols": [{"id": 0, "name": "x", "typeId": 0}],
    "blocks": [{"id": 0, "terminator": "return", "succs": []}]
  }
}
```

Draft invariants (to be formalized under `fermix#167`): all table `id`s are unique, every cross-table
`typeId` reference resolves, at least one function and one block exist, and CFG successor references
are closed within the block table.

### Draft `kind: "simd-vec"` (`fermix#167`)

Planned radix-independent SIMD witness over `Simd[T, N]` (`Vector T N` / `Fin N → BitVec w`-style
lane vectors). **No floating-point associativity or distributivity axioms are permitted**, and all
lane operations must be width-exact integer/bitwise semantics:

```json
{
  "schema": "fmx-tv-v3",
  "kind": "simd-vec",
  "source": "planned/simd_kernel.fmx",
  "elementType": "u32",
  "laneWidthBits": 32,
  "lanes": 4,
  "ops": [
    {"op": "add_wrapv", "lane": 0, "lhs": "a", "rhs": "b"},
    {"op": "xor", "lane": 1, "lhs": "a", "rhs": "b"}
  ]
}
```

Draft field rules: `elementType` is one of `"u8"`, `"u16"`, `"u32"`, `"u64"`, `"i8"`, `"i16"`, `"i32"`,
`"i64"`; `laneWidthBits` matches the element width; `lanes > 0`; every `op.lane` is in `[0, lanes)`;
only width-exact integer/bitwise ops (`add_wrapv`, `sub_wrapv`, `mul_wrapv`, `and`, `or`, `xor`,
`shl`, `shr`, `load`, `store`) are allowed — in particular no float reassociation rules.

---
