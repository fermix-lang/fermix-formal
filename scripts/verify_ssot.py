#!/usr/bin/env python3
"""Single-source-of-truth (SSOT) gate for `fermix-lang/fermix-formal`.

Zero third-party dependencies.  Exit status is strictly binary:
    0  every SSOT invariant holds
    1  at least one invariant is broken

Enforces bidirectional mechanical coupling across:
1. Toolchain: `lean-toolchain` <-> `formalization.yaml` <-> `README.md` & `README.zh-CN.md`.
2. Module inventory: every `FermixFormal/*.lean` module <-> `FermixFormalCore.lean`
   (import-reachable) <-> `AuditEnv.lean` (full-env Layer 1 reflection audit) <-> `SpecCheck.lean`
   <-> `README.md` <-> `formalization.yaml`.
3. CI artifacts: every core workflow and script exists and is named in `formalization.yaml`;
   all GitHub Actions `uses:` pins are 40-char (SHA-1) or 64-char (SHA-256) commit SHAs.
4. License & governance files: dual `LICENSE` + `LICENSE-MULAN`, `CITATION.cff`, `.zenodo.json`,
   `AGENTS.md`, `SECURITY.md`, no root `TODO.md`.
5. Repository-internal markdown links and backtick paths in `README*.md`, `AGENTS.md`, `docs/*.md`.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

import verify_ir_contract_sync

ROOT = Path(__file__).resolve().parent.parent

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*$")
VERSION_RE = re.compile(r":v?(\d+\.\d+\.\d+)\s*$")
PATH_TOKEN_RE = re.compile(r"^[A-Za-z0-9_.\-]+(?:/[A-Za-z0-9_.\-]+)*/?$")
FILE_SUFFIXES = (".lean", ".py", ".sh", ".yml", ".yaml", ".md", ".json", ".toml", ".cff")
REPO_DIRS = ("FermixFormal/", "docs/", "scripts/", ".github/", ".githooks/")
EXTERNAL_PREFIXES = ("crates/", "bootstrap/", "examples/", "std/")
LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
CODE_RE = re.compile(r"`([^`\n]+)`")
MATH_CHARS = set("^+\\${}=* \t")
USES_RE = re.compile(r"^\s*-?\s*uses:\s*([^\s#]+)")
SHA_PIN_RE = re.compile(r"^[^@]+@(?:[0-9a-f]{40}|[0-9a-f]{64})$")
FORMALIZATION_ARTIFACT_RE = re.compile(
    r"(?:\.github/workflows/[A-Za-z0-9_./-]+\.ya?ml"
    r"|scripts/[A-Za-z0-9_.-]+\.(?:py|sh))"
)

REQUIRED_FILES = (
    "LICENSE",
    "LICENSE-MULAN",
    "README.md",
    "README.zh-CN.md",
    "AGENTS.md",
    "SECURITY.md",
    "CITATION.cff",
    ".zenodo.json",
    "formalization.yaml",
    "lean-toolchain",
    "lakefile.lean",
    "Solution.lean",
    "SpecCheck.lean",
    "AuditEnv.lean",
    "FermixFormalCore.lean",
    "FermixFormal.lean",
    ".githooks/pre-commit",
    ".github/CODEOWNERS",
)

CORE_CI_ARTIFACTS = (
    ".github/workflows/guards.yml",
    ".github/workflows/lean_build.yml",
    ".github/workflows/independent-kernel.yml",
    "scripts/check_no_secrets.py",
    "scripts/verify_ssot.py",
    "scripts/check_axioms.py",
)

failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except OSError as exc:
        fail(f"cannot read {path.relative_to(ROOT)}: {exc}")
        return ""


def normalise(text: str) -> str:
    return re.sub(r"\s+", "", text)


def check_required_files() -> None:
    for rel in REQUIRED_FILES:
        if not (ROOT / rel).is_file():
            fail(f"missing required file: {rel}")
    if (ROOT / "TODO.md").exists():
        fail("root TODO.md is forbidden (track work in GitHub Issues/Discussions)")


def toolchain_version() -> str | None:
    text = read_text(ROOT / "lean-toolchain").strip()
    match = VERSION_RE.search(text)
    if not match:
        fail(f"lean-toolchain is not a recognised pin: {text!r}")
        return None
    return "v" + match.group(1)


def check_versions(version: str) -> None:
    for doc_name in ("README.md", "README.zh-CN.md"):
        doc = read_text(ROOT / doc_name)
        if not re.search(rf"Lean[^\n]{{0,40}}{re.escape(version)}", doc):
            fail(f"{doc_name} does not state `Lean {version}` (lean-toolchain SSOT)")

    formalization = read_text(ROOT / "formalization.yaml")
    if f'lean: "{version}"' not in formalization:
        fail(f'formalization.yaml must contain `lean: "{version}"`')
    for other in set(re.findall(r'lean:\s*"v(\d+\.\d+\.\d+)"', formalization)):
        if other != version.lstrip("v"):
            fail(f"formalization.yaml advertises a second Lean version v{other}")


def module_name(path: Path) -> str:
    return "FermixFormal." + path.stem


def strip_lean_comments(text: str) -> str:
    """Remove Lean 4 line (`--`) and nested block (`/- ... -/`) comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def imports_of(path: Path) -> set[str]:
    found: set[str] = set()
    for line in strip_lean_comments(read_text(path)).splitlines():
        match = IMPORT_RE.match(line)
        if match:
            found.add(match.group(1))
    return found


def reachable_modules() -> set[str]:
    graph: dict[str, set[str]] = {}
    for path in (ROOT / "FermixFormal").glob("*.lean"):
        graph[module_name(path)] = imports_of(path)
    core = ROOT / "FermixFormalCore.lean"
    graph["FermixFormalCore"] = imports_of(core)

    seen: set[str] = set()
    stack = ["FermixFormalCore"]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        stack.extend(graph.get(current, set()))
    return seen


def check_modules() -> None:
    audit_env_imports = imports_of(ROOT / "AuditEnv.lean")
    for req_mod in ("FermixFormal", "FermixFormalCore", "Solution", "SpecCheck"):
        if req_mod not in audit_env_imports:
            fail(f"AuditEnv.lean missing `import {req_mod}`")
    spec = read_text(ROOT / "SpecCheck.lean")
    readme = read_text(ROOT / "README.md")
    readme_zh = read_text(ROOT / "README.zh-CN.md")
    formalization = read_text(ROOT / "formalization.yaml")
    reachable = reachable_modules()

    modules = sorted((ROOT / "FermixFormal").glob("*.lean"))
    if not modules:
        fail("no FermixFormal/*.lean modules found")
        return

    for path in modules:
        name = module_name(path)
        rel = f"FermixFormal/{path.name}"
        if name not in reachable:
            fail(f"{rel} is not import-reachable from FermixFormalCore.lean")
        if name not in spec:
            fail(f"{rel} is not locked in SpecCheck.lean (expected `{name}`)")
        if rel not in readme:
            fail(f"{rel} is not registered in README.md")
        if rel not in readme_zh:
            fail(f"{rel} is not registered in README.zh-CN.md")
        if rel not in formalization:
            fail(f"{rel} is not listed in formalization.yaml `modules:`")


def check_ci_artifacts() -> None:
    text = normalise(read_text(ROOT / "formalization.yaml"))
    for rel in CORE_CI_ARTIFACTS:
        if not (ROOT / rel).is_file():
            fail(f"missing core CI artifact: {rel}")
        if normalise(rel) not in text:
            fail(f"formalization.yaml does not mention core CI artifact: {rel}")

    raw_form = read_text(ROOT / "formalization.yaml")
    for rel in sorted(set(FORMALIZATION_ARTIFACT_RE.findall(raw_form))):
        if not (ROOT / rel).is_file():
            fail(f"formalization.yaml references missing workflow/script: {rel}")

    wf_dir = ROOT / ".github" / "workflows"
    if wf_dir.is_dir():
        workflows = sorted({*wf_dir.glob("*.yml"), *wf_dir.glob("*.yaml")})
        for wf in workflows:
            for lineno, line in enumerate(read_text(wf).splitlines(), start=1):
                m = USES_RE.match(line)
                if m and not SHA_PIN_RE.match(m.group(1)):
                    fail(
                        f"{wf.relative_to(ROOT)}:{lineno}: unpinned GitHub Action `{m.group(1)}` "
                        "(must pin 40-char SHA-1 or 64-char SHA-256 commit SHA)"
                    )



STALE_SHA40_EN_RE = re.compile(r"40-char(?![^\n]*64-char)", re.IGNORECASE)
STALE_SHA40_ZH_RE = re.compile(r"40\s*位(?![^\n]*64\s*位)")


def check_doc_governance_invariants(root: Path = ROOT) -> list[str]:
    """Ensure governance docs do not retain stale 40-char-only SHA pinning rules."""
    local_errors: list[str] = []
    for doc_name in ("AGENTS.md", "README.md", "README.zh-CN.md"):
        doc = root / doc_name
        if not doc.is_file():
            continue
        for lineno, line in enumerate(doc.read_text(encoding="utf-8").splitlines(), start=1):
            if STALE_SHA40_EN_RE.search(line) or STALE_SHA40_ZH_RE.search(line):
                msg = (
                    f"{doc_name}:{lineno}: stale 40-char-only SHA wording "
                    "(must document both 40-char SHA-1 and 64-char SHA-256)"
                )
                local_errors.append(msg)
                if root == ROOT:
                    fail(msg)
    return local_errors


def resolves(path: Path, doc_dir: Path) -> bool:
    if (ROOT / path).exists():
        return True
    return (doc_dir / path).exists()


def check_links() -> None:
    documents = [ROOT / "README.md", ROOT / "README.zh-CN.md", ROOT / "AGENTS.md"]
    if (ROOT / "docs").is_dir():
        documents.extend(sorted((ROOT / "docs").glob("*.md")))
    root_files = {p.name for p in ROOT.iterdir() if p.is_file()}

    for doc in documents:
        if not doc.is_file():
            continue
        doc_dir = doc.parent
        text = read_text(doc)

        for target in LINK_RE.findall(text):
            target = target.strip().strip("<>").split()[0] if target.strip() else ""
            target = target.split("#", 1)[0]
            if not target or re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", target):
                continue
            if any(ch in MATH_CHARS for ch in target):
                continue
            if "/" not in target and "." not in target and target not in root_files:
                continue
            if not resolves(Path(target.lstrip("/")), doc_dir):
                fail(f"broken link in {doc.relative_to(ROOT)}: {target}")

        for token in CODE_RE.findall(text):
            token = token.strip().rstrip("/")
            if not token or not PATH_TOKEN_RE.match(token):
                continue
            if token in FILE_SUFFIXES:
                continue
            if token.startswith(".") and not token.startswith((".github/", ".githooks/")):
                continue
            if "/" not in token and token not in root_files:
                continue
            if token.startswith(EXTERNAL_PREFIXES):
                continue
            has_suffix = token.endswith(FILE_SUFFIXES)
            is_repo_dir = token.endswith(tuple(d.rstrip("/") for d in REPO_DIRS))
            if not has_suffix and not is_repo_dir:
                continue
            if not resolves(Path(token), doc_dir):
                fail(f"broken path in {doc.relative_to(ROOT)}: `{token}`")


def check_ir_contract_sync() -> None:
    snapshot_path = ROOT / "scripts" / "ir_contract_snapshot.json"
    if not snapshot_path.is_file():
        fail("missing IR contract snapshot: scripts/ir_contract_snapshot.json")
        return
    try:
        snapshot = json.loads(snapshot_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        fail(f"cannot parse scripts/ir_contract_snapshot.json: {exc}")
        return
    for err in verify_ir_contract_sync.check_lean_against_snapshot(ROOT, snapshot):
        fail(err)


def main() -> int:
    check_required_files()
    version = toolchain_version()
    if version is not None:
        check_versions(version)
    check_modules()
    check_ci_artifacts()
    check_doc_governance_invariants()
    check_links()
    check_ir_contract_sync()

    if failures:
        print("verify_ssot: FAILED", file=sys.stderr)
        for message in failures:
            print(f"  - {message}", file=sys.stderr)
        return 1

    print(
        f"verify_ssot: OK (Lean {version}; "
        f"{len(list((ROOT / 'FermixFormal').glob('*.lean')))} core modules)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
