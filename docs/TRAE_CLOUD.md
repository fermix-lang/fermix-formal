# Trae Cloud Agent Handbook (`fermix-lang/fermix-formal`)

> Load this file only when running inside **Trae Cloud** (or an unattended cloud coding agent). Local desktop IDE sessions continue to use `scripts/trae_hook_guard.py` and `scripts/trae_hook_policy.json`.

## 1. Two-Layer Cloud Enforcement Boundary

- **Rule injection**: Trae Cloud does **not** execute local desktop IDE hook configs. It automatically loads root `AGENTS.md`, which routes cloud sessions here (`docs/TRAE_CLOUD.md`).
- **Hard enforcement**: GitHub Actions CI (`guards.yml`, `lean_build.yml`, `independent-kernel.yml`, and branch protection) is the hard enforcement backstop.
- **Protected paths excluded from unattended cloud queues**: Never edit protected governance or toolchain paths (root `TODO.md`, `.github/workflows/**`, `lakefile.lean`, `lean-toolchain`, `scripts/**`) or weaken locks in `SpecCheck.lean` / `Challenge.lean` during unattended cloud runs; fix proof or model root causes instead.

## 2. 4-Lane Claiming & Continuous Queueing Protocol

- **Eligible tasks**: Pick only issues labeled `agent:ready` (respecting `track:no-seed` when present) without `human:architecture`, `status:in-progress`, or `status:blocked`.
- **Step 1 atomic claim**: Before creating a branch or editing files, claim the issue with a free lane (`lane:agent-1` through `lane:agent-4`):
  `gh issue edit <ISSUE_NUMBER> --remove-label agent:ready --add-label lane:agent-N --add-label status:in-progress`
- **Continuous multi-issue queueing**: After opening a verified PR on an orthogonal branch, continue to the next eligible `agent:ready` issue in your assigned lane rather than stopping idle after one PR, staying within allowed file boundaries.
- **Blocked handoff**: If blocked by an unresolved spec question, missing dependency, or protected-file boundary, remove `status:in-progress`, apply `status:blocked`, and post a concise blocker note.

## 3. Cloud Container Environment Notes

- After updating a cloud environment's Install Command, always start a **new task** instead of clicking retry on a failed session snapshot.
- In shared org-wide Node 24 cloud images, install pnpm directly via `npm install -g pnpm@<ver> --force` rather than `corepack enable`.
