# Fermix Translation Validation JSON Witness Schema (`fmx-tv-v1`)

This document specifies the deterministic JSON witness format consumed by the executable Lean 4 translation validator CLI (`lake exe fmx-tv`, implemented in `TvCli.lean` on top of the pure-kernel soundness core in `FermixFormal/TranslationValidator.lean`).

`fermix1` (Phase 2 emitter, `Refs fermix-lang/fermix#106`) can serialize surface IR (`SurfStmt`) and compiler-lowered defer-free core IR (`CoreStmt`) directly to this schema and invoke `lake exe fmx-tv --check <witness.json>` to obtain a machine-checked semantic equivalence verdict.

---

## Top-Level Witness Object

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

---

## `SurfStmt` Node Encoding (14 Constructors)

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

---

## `CoreStmt` Node Encoding (11 Constructors — Structurally Defer-Free)

`CoreStmt` supports the same node encodings **except** `"block"`, `"defer"`, and `"errdefer"`, which are rejected by the decoder because lowered Core IR must be structurally defer-free:

- Allowed `"op"` values: `"skip"`, `"builtinPrint"`, `"builtinAssert"`, `"builtinPanic"`, `"call"`, `"assign"`, `"sinkReinit"`, `"seq"`, `"ifThenElse"`, `"retOk"`, `"retErr"`.
- Disallowed `"op"` values: `"block"`, `"defer"`, `"errdefer"` (exit code `2` with schema decode error).

---

## CLI Interface & Verdict JSON Output

### Commands

```bash
# Run built-in positive and negative validation tests
lake exe fmx-tv --self-test

# Validate an external JSON witness file
lake exe fmx-tv --check path/to/witness.json
```

### Exit Codes (`--check`)

| Exit Code | Meaning |
| :--- | :--- |
| `0` | `PASS` — `validateWitness surface lowered = .ok` (certified `evalCore lowered = evalSurfProgram surface`). |
| `1` | `FAIL` — `validateWitness surface lowered = .mismatch expected actual` (semantic divergence detected). |
| `2` | I/O, JSON syntax, or `fmx-tv-v1` schema decode error. |

### `PASS` Verdict Example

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

### `FAIL` Verdict Example (Dropped `@print(42)` Bug)

```json
{
  "status": "FAIL",
  "schema": "fmx-tv-v1",
  "name": "dropped_defer_print",
  "expected": {
    "trace": [
      {"val": 1, "event": "print"},
      {"val": 42, "event": "print"}
    ],
    "outcome": {"val": 0, "kind": "retOk"}
  },
  "actual": {
    "trace": [
      {"val": 1, "event": "print"}
    ],
    "outcome": {"val": 0, "kind": "retOk"}
  }
}
```

### Example Witness File (`defer @print(42); @print(1); return ok 0`)

```json
{
  "schema": "fmx-tv-v1",
  "name": "defer_inline_print",
  "surface": {
    "op": "seq",
    "s1": { "op": "defer", "body": { "op": "builtinPrint", "val": 42 } },
    "s2": {
      "op": "seq",
      "s1": { "op": "builtinPrint", "val": 1 },
      "s2": { "op": "retOk", "val": 0 }
    }
  },
  "lowered": {
    "op": "seq",
    "s1": { "op": "builtinPrint", "val": 1 },
    "s2": {
      "op": "seq",
      "s1": { "op": "builtinPrint", "val": 42 },
      "s2": { "op": "retOk", "val": 0 }
    }
  }
}
```
