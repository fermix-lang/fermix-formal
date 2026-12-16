# AGENTS.md — Formalization & Governance Rules for `fermix-lang/fermix-formal`

This repository is public and serves as the machine-checked formal metatheory companion to
[fermix-lang/fermix](https://github.com/fermix-lang/fermix).  The rules below are mechanical
on purpose: they are enforced by `scripts/check_no_secrets.py`, `scripts/verify_ssot.py`,
`scripts/check_axioms.py`, `.githooks/pre-commit`, and GitHub Actions CI.

---

## 1. Stage files by name. Never `git add -A`, `git add .`, or `git commit -a`

Every commit names its paths explicitly:

```bash
git add lakefile.lean FermixFormal/MVS.lean SpecCheck.lean AuditAxioms.lean
git commit -m "feat(mvs): prove field-level exclusivity"
```

A blanket add sweeps up untracked scratch files, build outputs, or credentials.

## 2. Every scratch response, token, and temporary file lives outside the repository

Write HTTP responses, `access_token`s, `pending_secret`s, downloaded logs, and one-off scripts
to the system temporary directory (`/tmp` on POSIX, `%TEMP%` on Windows) — never inside the
repository, not even briefly.

## 3. Nothing that looks like a credential or stray root JSON is committed

`scripts/check_no_secrets.py` refuses, in the staged set (pre-commit) or tracked tree (CI):

- content matching `access_token`, `pending_secret`, `Bearer <credential>`, GitHub tokens,
  AWS key ids, Slack tokens, or PEM private keys;
- any `.json` file at the repository root other than `comparator.json`, `lake-manifest.json`,
  and `.zenodo.json`;
- forbidden scratch files and root `TODO.md` (track work in GitHub Issues);
- symlinks.

## 4. Local hooks & gates

Enable the repository pre-commit hook once per clone:

```bash
git config core.hooksPath .githooks
```

Run lightweight gates locally before every PR:

```bash
python3 scripts/check_no_secrets.py --tree
python3 scripts/verify_ssot.py
lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck
python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice
```

`git commit --no-verify` is forbidden except when the hook itself is broken (and must be
explicitly explained in the commit message).

## 5. Statement / Proof Separation (Comparator Architecture)

- **`Challenge.lean`** is the **ONLY** file in the repository allowed to contain `sorry`.
  It declares the standalone specification definitions and advertised theorem statements.
- **`FermixFormal/*.lean`**, **`FermixFormalCore.lean`**, **`FermixFormal.lean`**,
  **`Solution.lean`**, and **`SpecCheck.lean`** MUST build with:
  - zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`;
  - `-KwarningAsError=true`;
  - axioms strictly within `{propext, Quot.sound, Classical.choice}` (`AuditAxioms.lean`);
  - standalone kernel replay via `leanchecker` and independent Rust kernel replay via `nanoda`.
- **`SpecCheck.lean`** locks every core definition (`rfl`) and final theorem type (`exact`).
  Never weaken a lock in `SpecCheck.lean` or a statement in `Challenge.lean` to make a proof pass.

## 6. Bidirectional SSOT Coupling (`scripts/verify_ssot.py`)

`⇄` means editing either side requires updating the other in the same PR:

- `lean-toolchain` ⇄ `formalization.yaml` (`toolchain.lean`) ⇄ `README.md` & `README.zh-CN.md`
- Every `FermixFormal/*.lean` module ⇄ `FermixFormalCore.lean` (import-reachable) ⇄
  `AuditAxioms.lean` (`#print axioms`) ⇄ `SpecCheck.lean` (`rfl`/`exact` lock) ⇄
  `README.md` & `README.zh-CN.md` ⇄ `formalization.yaml` (`modules:`)
- `comparator.json` (`theorem_names`) ⇄ `Challenge.lean` ⇄ `FermixFormal/Basic.lean` ⇄
  `AuditAxioms.lean`
- Core CI workflows & scripts ⇄ `formalization.yaml` (and every GitHub Action `uses:` must
  pin a 40-char (SHA-1) or 64-char (SHA-256) commit SHA)

## 7. Proof Style

- Proofs default to `grind`, falling back to `omega`, `simp`, or `decide` where lighter or
  where `grind` does not apply.
- Keep core formalization **zero external Lean dependencies** (pure Lean 4 standard library)
  so builds, `leanchecker`, and `nanoda` run fast and every module opens directly in browser
  Lean IDEs.
- Never use `native_decide` (avoids `Lean.ofReduceBool` / `Lean.trustCompiler`).

## 8. Branch & PR Workflow

1. Never push directly to `main` after initial bootstrap; work on a feature branch
   (`git switch -c feat/<topic> origin/main`).
2. Run `scripts/check_no_secrets.py --tree`, `scripts/verify_ssot.py`, `lake build`, and
   `scripts/check_axioms.py`.
3. Stage files explicitly by name (`git add <file> ...`) and open a PR to `main` using a
   Conventional Commits title and a top-level `## 简体中文` section before `## Summary`.
4. Wait for `guards.yml` and `lean_build.yml` to pass; add the `run-independent-kernel` label
   when triggering `independent-kernel.yml` (`nanoda`) on a PR.
5. Squash-merge via PR; `pr-cleanup.yml` automatically deletes the merged branch.

## 9. Org-Wide Doc Tavern Roundtable & 4-Lane Trae Cloud Claiming Protocol

- **Doc Tavern Roundtable**: Architecture, governance, documentation, and cross-repo policy
  changes follow the org-wide [Doc Tavern Roundtable](https://github.com/fermix-lang/.github/blob/main/governance/doc-tavern/README.md)
  process before landing.
- **4-Lane Trae Cloud Claiming**: Unattended Trae cloud sessions (guarded by `.trae/hooks.json`
  and `scripts/trae_hook_guard.py`) operate across four parallel lanes:
  1. Pick only issues labeled `agent:ready` (respecting `track:no-seed` when present).
  2. Claim the issue with a free lane label (`lane:agent-1` through `lane:agent-4`) plus
     `status:in-progress` before creating a branch or editing files.
  3. Never pick up or modify issues labeled `human:architecture`.
  4. Never edit protected governance/toolchain paths (root `TODO.md`, `.trae/**`,
     `.github/workflows/**`, `lakefile.lean`, `lakefile.toml`, `lean-toolchain`, `scripts/**`)
     during unattended runs; fix proof or code root causes instead.
