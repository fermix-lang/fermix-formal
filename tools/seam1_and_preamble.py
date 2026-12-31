#!/usr/bin/env python3
"""Offline companion verifier for Seam 1 (`FMX-ENV-V1`) and `FMX_PREAMBLE_ABI` v1 manifests.

Pure Python 3 standard library only; mirrors:
- `FermixFormal/FCoreV2.lean` and `fermix` `backends/native/native_core.fmx` (`fermix#433` / `#499`)
- `FermixFormal/SourceCrossCheck.lean` (`FMX_PREAMBLE_ABI` v1 fail-closed manifest consumer)

Note: upstream `fermix@62fd733` does not yet emit a standalone `FMX_PREAMBLE_ABI` manifest
artifact (its macros are emitted from `bootstrap/stage1/src/emit_expr_types.fmx`).
`build_fermix_62fd733_reference_manifest()` provides the exact consumer-side snapshot.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

FNV1A_32_OFFSET = 0x811C9DC5
FNV1A_32_PRIME = 0x01000193
U32_MASK = 0xFFFFFFFF

ENVELOPE_MAGIC_PREFIX = b"; FMX-ENV-V1 "
ENVELOPE_SCHEMA_NAME = "fcore_v2_hir_cfg"
ENVELOPE_IR_VER = 2

NATIVE_IR_ERR_BAD_SCHEMA = 5
NATIVE_IR_ERR_BYPASS = 6
NATIVE_IR_ERR_BAD_ENVELOPE = 7
NATIVE_IR_ERR_BAD_CHECKSUM = 8

PREAMBLE_ABI_SCHEMA = "FMX_PREAMBLE_ABI"
PREAMBLE_ABI_VERSION = 1

FORBIDDEN_DEFINE_NAMES = frozenset(
    {
        "fmx_idx_check",
        "fermix_trap",
        "fermix_trap_code",
        "abort",
        "__builtin_trap",
        "exit",
        "_Exit",
    }
)

_HEX8_LOWER_RE = re.compile(rb"^[0-9a-f]{8}$")
_DEC_RE = re.compile(rb"^[0-9]+")


def fnv1a_32(data: bytes) -> int:
    """Compute FNV-1a 32-bit digest matching `fcore_fnv1a_32_slice` and `FCoreV2.fnv1a32Bytes`."""
    h = FNV1A_32_OFFSET
    for b in data:
        h = (h ^ b) & U32_MASK
        h = (h * FNV1A_32_PRIME) & U32_MASK
    return h


def fnv1a_32_hex(data: bytes) -> str:
    """Compute canonical 8-char lowercase hex FNV-1a 32-bit digest."""
    return f"{fnv1a_32(data):08x}"


class WireEnvelopeError(ValueError):
    """Fail-closed Seam 1 `FMX-ENV-V1` wire envelope validation error."""

    def __init__(self, code: int, reason: str, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.reason = reason


@dataclass(frozen=True)
class ValidatedWireEnvelope:
    schema: str
    ir_ver: int
    abi_hash: int
    hir_cfg_lowered: bool
    payload_len: int
    checksum: int
    payload: bytes


def has_payload_bypass_marker(payload: bytes) -> bool:
    """Mirror `native_core.fmx` payload leading comment bypass scan."""
    pos = 0
    n = len(payload)
    at_line_start = True
    while pos < n:
        ch = payload[pos]
        if at_line_start and ch == 59:  # ';'
            if payload.startswith(b"; hir_cfg_bypass=1", pos) or payload.startswith(
                b"; lowering_boundary=bypass", pos
            ):
                return True
            at_line_start = False
        elif ch == 10:  # '\n'
            at_line_start = True
        elif at_line_start and ch not in (32, 9, 13):
            return False
        pos += 1
    return False


def emit_wire_envelope(abi_hash: int, payload: bytes) -> bytes:
    """Emit a canonical Seam 1 `FMX-ENV-V1` wire envelope matching `native_core.fmx`."""
    csum = fnv1a_32(payload)
    header = (
        f"; FMX-ENV-V1 schema={ENVELOPE_SCHEMA_NAME} ir_ver={ENVELOPE_IR_VER} "
        f"abi_hash={abi_hash & U32_MASK:08x} hir_cfg_lowered=1 "
        f"payload_len={len(payload)} checksum={csum:08x}\n"
    ).encode("ascii")
    return header + payload


def _expect_prefix(buf: bytes, pos: int, prefix: bytes) -> int:
    if not buf.startswith(prefix, pos):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE,
            "badEnvelope",
            f"expected {prefix!r} at byte offset {pos}",
        )
    return pos + len(prefix)


def validate_wire_envelope(buf: bytes) -> ValidatedWireEnvelope:
    """Validate a Seam 1 `FMX-ENV-V1` wire envelope fail-closed."""
    pos = _expect_prefix(buf, 0, ENVELOPE_MAGIC_PREFIX)
    pos = _expect_prefix(buf, pos, b"schema=")
    schema_prefix = f"{ENVELOPE_SCHEMA_NAME} ".encode("ascii")
    if not buf.startswith(schema_prefix, pos):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_SCHEMA, "badSchema", "unexpected wire envelope schema"
        )
    pos += len(schema_prefix)

    pos = _expect_prefix(buf, pos, b"ir_ver=")
    if not buf.startswith(b"2 ", pos):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_SCHEMA, "badSchema", "unexpected wire envelope ir_ver"
        )
    pos += 2

    pos = _expect_prefix(buf, pos, b"abi_hash=")
    abi_hex = buf[pos : pos + 8]
    if not _HEX8_LOWER_RE.match(abi_hex):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE, "badEnvelope", "malformed lowercase hex8 abi_hash"
        )
    abi_hash = int(abi_hex, 16)
    pos += 8
    pos = _expect_prefix(buf, pos, b" ")

    pos = _expect_prefix(buf, pos, b"hir_cfg_lowered=")
    if buf.startswith(b"1 ", pos):
        pos += 2
    elif buf.startswith(b"0 ", pos):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BYPASS, "bypass", "hir_cfg_lowered=0 bypass rejected"
        )
    else:
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE, "badEnvelope", "malformed hir_cfg_lowered flag"
        )

    pos = _expect_prefix(buf, pos, b"payload_len=")
    m_dec = _DEC_RE.match(buf[pos:])
    if m_dec is None:
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE, "badEnvelope", "missing decimal payload_len"
        )
    digits = m_dec.group(0)
    payload_len = int(digits)
    if payload_len > len(buf):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE, "badEnvelope", "payload_len exceeds buffer length"
        )
    pos += len(digits)
    pos = _expect_prefix(buf, pos, b" ")

    pos = _expect_prefix(buf, pos, b"checksum=")
    csum_hex = buf[pos : pos + 8]
    if not _HEX8_LOWER_RE.match(csum_hex):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE, "badEnvelope", "malformed lowercase hex8 checksum"
        )
    expected_csum = int(csum_hex, 16)
    pos += 8
    pos = _expect_prefix(buf, pos, b"\n")

    payload = buf[pos:]
    if len(payload) != payload_len:
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_ENVELOPE,
            "badEnvelope",
            f"payload length mismatch: declared {payload_len}, actual {len(payload)}",
        )
    actual_csum = fnv1a_32(payload)
    if actual_csum != expected_csum:
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BAD_CHECKSUM,
            "badChecksum",
            f"checksum mismatch: declared {expected_csum:08x}, actual {actual_csum:08x}",
        )
    if has_payload_bypass_marker(payload):
        raise WireEnvelopeError(
            NATIVE_IR_ERR_BYPASS, "bypass", "bypass marker in payload header comment"
        )
    return ValidatedWireEnvelope(
        schema=ENVELOPE_SCHEMA_NAME,
        ir_ver=ENVELOPE_IR_VER,
        abi_hash=abi_hash,
        hir_cfg_lowered=True,
        payload_len=payload_len,
        checksum=actual_csum,
        payload=payload,
    )


Token = tuple[str, ...]


@dataclass(frozen=True)
class PreambleMacroEntry:
    name: str
    rhs: tuple[Token, ...]

    def to_json_obj(self) -> dict[str, Any]:
        return {"name": self.name, "rhs": [list(tok) for tok in self.rhs]}


@dataclass(frozen=True)
class PreambleAbiManifest:
    schema: str
    version: int
    compiler_abi: str
    checksum: str
    macros: tuple[PreambleMacroEntry, ...]

    def to_json_obj(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "version": self.version,
            "compilerAbi": self.compiler_abi,
            "checksum": self.checksum,
            "macros": [m.to_json_obj() for m in self.macros],
        }


def _serialize_tok_line(tok: Token) -> str:
    if len(tok) == 2 and tok[0] == "ident":
        return f"I:{tok[1]}\n"
    if len(tok) == 2 and tok[0] == "num":
        return f"N:{tok[1]}\n"
    if len(tok) == 2 and tok[0] == "sym" and len(tok[1]) == 1:
        return f"S:{tok[1]}\n"
    if tok == ("strLit",):
        return "Q\n"
    if tok == ("charLit",):
        return "C\n"
    if tok == ("newline",):
        return "L\n"
    raise ValueError(f"unsupported preamble token: {tok!r}")


def serialize_preamble_manifest(manifest: PreambleAbiManifest) -> bytes:
    """Canonical serialization matching `SourceCrossCheck.serializePreambleManifest`."""
    parts = [
        f"FMX_PREAMBLE_ABI\nv={manifest.version}\nabi={manifest.compiler_abi}\n",
    ]
    for entry in manifest.macros:
        parts.append(f"M:{entry.name}\n")
        for tok in entry.rhs:
            parts.append(_serialize_tok_line(tok))
        parts.append("E\n")
    return "".join(parts).encode("utf-8")


def compute_preamble_manifest_checksum(manifest: PreambleAbiManifest) -> str:
    """Compute canonical 8-char lowercase hex FNV-1a 32-bit digest matching Lean."""
    return fnv1a_32_hex(serialize_preamble_manifest(manifest))


def mk_preamble_manifest(
    compiler_abi: str, macros: list[PreambleMacroEntry]
) -> PreambleAbiManifest:
    """Build a checksummed `FMX_PREAMBLE_ABI` v1 manifest."""
    draft = PreambleAbiManifest(
        schema=PREAMBLE_ABI_SCHEMA,
        version=PREAMBLE_ABI_VERSION,
        compiler_abi=compiler_abi,
        checksum="",
        macros=tuple(macros),
    )
    return PreambleAbiManifest(
        schema=draft.schema,
        version=draft.version,
        compiler_abi=draft.compiler_abi,
        checksum=compute_preamble_manifest_checksum(draft),
        macros=draft.macros,
    )


def validate_preamble_manifest(
    manifest: PreambleAbiManifest, audited_names: list[str] | None = None
) -> list[str]:
    """Validate an `FMX_PREAMBLE_ABI` manifest fail-closed; empty list means valid."""
    audited = set(audited_names or [])
    errors: list[str] = []
    if manifest.schema != PREAMBLE_ABI_SCHEMA:
        return [f"preambleManifestBadSchema: {manifest.schema!r}"]
    if manifest.version != PREAMBLE_ABI_VERSION:
        return [f"preambleManifestBadVersion: {manifest.version!r}"]
    if not manifest.compiler_abi:
        return ["preambleManifestBadAbi: empty compilerAbi"]
    if not manifest.macros:
        return ["preambleManifestEmpty: macros must be non-empty"]
    computed = compute_preamble_manifest_checksum(manifest)
    if manifest.checksum != computed:
        return [
            f"preambleManifestBadChecksum: declared={manifest.checksum!r}, computed={computed!r}"
        ]
    seen_names: set[str] = set()
    for entry in manifest.macros:
        if not entry.name or not entry.rhs or "\n" in entry.name or "\r" in entry.name:
            errors.append(f"preambleManifestInvalidEntry: {entry.name!r}")
            continue
        if entry.name in seen_names:
            errors.append(f"preambleManifestDuplicateMacro: {entry.name!r}")
        else:
            seen_names.add(entry.name)
        if (
            entry.name in FORBIDDEN_DEFINE_NAMES
            or entry.name in audited
            or any(f"fmx_{fn}" == entry.name for fn in audited)
        ):
            errors.append(f"forbiddenCDefine: {entry.name!r}")
    return errors


def _decode_tok_json(raw: Any) -> Token:
    if not isinstance(raw, list) or len(raw) not in (1, 2):
        raise ValueError(f"token must be a 1- or 2-element list, got {raw!r}")
    if not all(isinstance(x, str) for x in raw):
        raise ValueError(f"token elements must be strings, got {raw!r}")
    tok = tuple(raw)
    _serialize_tok_line(tok)
    return tok


def load_preamble_manifest_json(path: Path) -> PreambleAbiManifest:
    """Strictly decode a JSON `FMX_PREAMBLE_ABI` manifest file."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise TypeError("manifest root must be a JSON object")
    expected_keys = {"schema", "version", "compilerAbi", "checksum", "macros"}
    if set(data.keys()) != expected_keys:
        raise ValueError(
            f"unexpected manifest keys: got {sorted(data.keys())}, expected {sorted(expected_keys)}"
        )
    if (
        not isinstance(data["schema"], str)
        or not isinstance(data["version"], int)
        or isinstance(data["version"], bool)
        or not isinstance(data["compilerAbi"], str)
        or not isinstance(data["checksum"], str)
        or not isinstance(data["macros"], list)
    ):
        raise TypeError("invalid field type in preamble manifest")
    entries: list[PreambleMacroEntry] = []
    for item in data["macros"]:
        if not isinstance(item, dict) or set(item.keys()) != {"name", "rhs"}:
            raise ValueError(f"invalid macro entry object: {item!r}")
        if not isinstance(item["name"], str) or not isinstance(item["rhs"], list):
            raise TypeError(f"invalid macro entry fields: {item!r}")
        entries.append(
            PreambleMacroEntry(
                name=item["name"],
                rhs=tuple(_decode_tok_json(t) for t in item["rhs"]),
            )
        )
    return PreambleAbiManifest(
        schema=data["schema"],
        version=data["version"],
        compiler_abi=data["compilerAbi"],
        checksum=data["checksum"],
        macros=tuple(entries),
    )


def build_fermix_62fd733_reference_manifest() -> PreambleAbiManifest:
    """Return the consumer-side `FMX_PREAMBLE_ABI` v1 snapshot matching `fermix@62fd733`.

    Upstream `fermix` does not yet emit a standalone manifest file; freestanding `FMX_TRAP`
    uses `fermix_trap_code` (`bootstrap/stage1/src/emit_expr_types.fmx:1226`).
    """
    macros = [
        PreambleMacroEntry(
            name="FMX_LINK_NAME",
            rhs=(
                ("sym", "("),
                ("ident", "sym"),
                ("sym", ")"),
                ("ident", "__asm__"),
                ("sym", "("),
                ("ident", "sym"),
                ("sym", ")"),
            ),
        ),
        PreambleMacroEntry(
            name="FMX_TRAP",
            rhs=(
                ("sym", "("),
                ("ident", "code"),
                ("sym", ")"),
                ("ident", "do"),
                ("sym", "{"),
                ("ident", "fermix_trap_code"),
                ("sym", "("),
                ("sym", "("),
                ("ident", "uint32_t"),
                ("sym", ")"),
                ("sym", "("),
                ("ident", "code"),
                ("sym", ")"),
                ("sym", ")"),
                ("sym", ";"),
                ("ident", "for"),
                ("sym", "("),
                ("sym", ";"),
                ("sym", ";"),
                ("sym", ")"),
                ("sym", "{"),
                ("sym", "}"),
                ("sym", "}"),
                ("ident", "while"),
                ("sym", "("),
                ("num", "0"),
                ("sym", ")"),
            ),
        ),
        PreambleMacroEntry(
            name="FMX_TRAP_MSG",
            rhs=(
                ("sym", "("),
                ("ident", "code"),
                ("sym", ","),
                ("ident", "msg"),
                ("sym", ")"),
                ("ident", "do"),
                ("sym", "{"),
                ("sym", "("),
                ("ident", "void"),
                ("sym", ")"),
                ("sym", "("),
                ("ident", "msg"),
                ("sym", ")"),
                ("sym", ";"),
                ("ident", "FMX_TRAP"),
                ("sym", "("),
                ("ident", "code"),
                ("sym", ")"),
                ("sym", ";"),
                ("sym", "}"),
                ("ident", "while"),
                ("sym", "("),
                ("num", "0"),
                ("sym", ")"),
            ),
        ),
    ]
    return mk_preamble_manifest("1.0.0-beta.2", macros)
