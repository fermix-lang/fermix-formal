"""Unit tests for .github/ci-routes.json and CI Manifest Router wiring."""

from __future__ import annotations

import fnmatch
import json
import re
import unittest
from functools import cache
from pathlib import Path
from typing import Any

try:
    import yaml  # type: ignore[import-untyped]
except ModuleNotFoundError:
    yaml = None

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = REPO_ROOT / ".github" / "ci-routes.json"
LEAN_WORKFLOW_PATH = REPO_ROOT / ".github" / "workflows" / "lean_build.yml"
EXPECTED_CI_ROUTE_RE = re.compile(
    r"fermix-lang/\.github/\.github/actions/ci-route@(?:[0-9a-f]{40}|[0-9a-f]{64})\b"
)


def _check_unique_yaml_keys_stdlib(text: str) -> dict[str, dict]:
    """Minimal stdlib YAML check for duplicate top-level, on:, and jobs: keys."""
    top_keys: set[str] = set()
    on_keys: set[str] = set()
    jobs: dict[str, dict] = {}
    section: str | None = None
    current_job: str | None = None
    current_job_keys: set[str] = set()

    for lineno, raw in enumerate(text.splitlines(), start=1):
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(raw) - len(raw.lstrip(" "))
        m = re.match(r"^([A-Za-z0-9_-]+):", stripped)
        if indent == 0 and m:
            key = m.group(1)
            if key in top_keys:
                raise AssertionError(f"Duplicate top-level YAML key {key!r} at line {lineno}")
            top_keys.add(key)
            section = key
            current_job = None
            continue
        if section == "on" and indent == 2 and m:
            key = m.group(1)
            if key in on_keys:
                raise AssertionError(f"Duplicate 'on' YAML key {key!r} at line {lineno}")
            on_keys.add(key)
            continue
        if section == "jobs" and indent == 2 and m:
            job_id = m.group(1)
            if job_id in jobs:
                raise AssertionError(f"Duplicate job key {job_id!r} at line {lineno}")
            jobs[job_id] = {}
            current_job = job_id
            current_job_keys = set()
            continue
        if section == "jobs" and current_job is not None and indent == 4 and m:
            key = m.group(1)
            if key in current_job_keys:
                raise AssertionError(
                    f"Duplicate key {key!r} in job {current_job!r} at line {lineno}"
                )
            current_job_keys.add(key)
            value = stripped.split(":", 1)[1].strip()
            jobs[current_job][key] = value
    return {"top_keys": top_keys, "on_keys": on_keys, "jobs": jobs}


def _load_yaml_unique_pyyaml(path: Path) -> dict:
    assert yaml is not None

    class _UniqueKeyLoader(yaml.SafeLoader):
        pass

    def _construct_mapping(
        loader: _UniqueKeyLoader, node: yaml.MappingNode, deep: bool = False
    ) -> dict:
        loader.flatten_mapping(node)
        mapping = {}
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node, deep=deep)
            if key in mapping:
                raise yaml.constructor.ConstructorError(
                    "while constructing a mapping",
                    node.start_mark,
                    f"found duplicate key {key!r}",
                    key_node.start_mark,
                )
            mapping[key] = loader.construct_object(value_node, deep=deep)
        return mapping

    _UniqueKeyLoader.add_constructor(
        yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _construct_mapping
    )
    return yaml.load(path.read_text(encoding="utf-8"), Loader=_UniqueKeyLoader)


def _normalize_repo_path(raw_path: str) -> str:
    cleaned = raw_path.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned.lstrip("/")


def _match_pattern(path: str, pattern: str) -> bool:
    p_parts = tuple(_normalize_repo_path(path).split("/"))
    g_parts = tuple(_normalize_repo_path(pattern).split("/"))

    @cache
    def _match(p_idx: int, g_idx: int) -> bool:
        if g_idx == len(g_parts):
            return p_idx == len(p_parts)
        token = g_parts[g_idx]
        if token == "**":
            return _match(p_idx, g_idx + 1) or (
                p_idx < len(p_parts) and _match(p_idx + 1, g_idx)
            )
        if p_idx == len(p_parts):
            return False
        return fnmatch.fnmatchcase(p_parts[p_idx], token) and _match(
            p_idx + 1, g_idx + 1
        )

    return _match(0, 0)


def _evaluate_org_ci_route_contract(
    manifest: dict[str, Any],
    *,
    event: str,
    files: list[str] | None = None,
) -> dict[str, Any]:
    """Mirror of `fermix-lang/.github/.github/actions/ci-route` fail-closed contract."""
    lanes_cfg: dict[str, dict[str, Any]] = manifest["lanes"]
    all_true = {lane: True for lane in lanes_cfg}
    always_full_events = set(manifest.get("always_full_events", []))
    always_full_paths = list(manifest.get("always_full_paths", []))
    known_top = set(manifest.get("known_top_level_paths", []))
    docs_events = set(manifest.get("docs_only_routable_events", []))
    docs_patterns = list(manifest.get("docs_only_patterns", []))
    is_docs_candidate = bool(event and event in docs_events and docs_patterns)

    if not event or (event in always_full_events and not is_docs_candidate):
        return {"mode": "full", "lanes": all_true}

    changed = [_normalize_repo_path(f) for f in (files or []) if _normalize_repo_path(f)]
    if not changed:
        return {"mode": "full", "lanes": all_true}

    for path in changed:
        if any(_match_pattern(path, pat) for pat in always_full_paths):
            return {"mode": "full", "lanes": all_true}

    if known_top:
        for path in changed:
            if path.split("/", 1)[0] not in known_top:
                return {"mode": "full", "lanes": all_true}

    if is_docs_candidate:
        non_doc = next(
            (
                p
                for p in changed
                if not any(_match_pattern(p, pat) for pat in docs_patterns)
            ),
            None,
        )
        if non_doc is None:
            return {
                "mode": "merge-group-docs-only",
                "lanes": {
                    k: bool(cfg.get("always_run", False))
                    or bool(cfg.get("always", False))
                    for k, cfg in lanes_cfg.items()
                },
            }
        if event in always_full_events:
            return {"mode": "full", "lanes": all_true}

    return {
        "mode": "pr-routed",
        "lanes": {
            k: (
                True
                if bool(cfg.get("always_run", False))
                or bool(cfg.get("always", False))
                else any(
                    _match_pattern(p, pat)
                    for p in changed
                    for pat in cfg.get("patterns", [])
                )
            )
            for k, cfg in lanes_cfg.items()
        },
    }


class TestCiRoutes(unittest.TestCase):
    def test_manifest_schema_and_structure(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(manifest.get("schema"), "fermix-ci-routes-v1")
        self.assertEqual(
            manifest.get("always_full_events"),
            ["push", "merge_group", "workflow_dispatch"],
        )
        self.assertEqual(
            manifest.get("docs_only_routable_events"),
            ["pull_request", "merge_group"],
        )
        self.assertTrue(manifest.get("docs_only_patterns"))
        self.assertIsInstance(manifest.get("always_full_paths"), list)
        self.assertIn(".github/ci-routes.json", manifest["always_full_paths"])
        self.assertIn(
            ".github/workflows/lean_build.yml", manifest["always_full_paths"]
        )
        self.assertIsInstance(manifest.get("known_top_level_paths"), list)
        self.assertGreater(len(manifest["known_top_level_paths"]), 0)

        lanes = manifest.get("lanes")
        self.assertIsInstance(lanes, dict)
        self.assertIn("governance", lanes)
        self.assertTrue(lanes["governance"].get("always_run"))
        self.assertIn("lean_build", lanes)
        self.assertIn("docs_and_tools", lanes)

    def test_docs_only_pr_fast_path_and_fail_closed_routing(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        docs_res = _evaluate_org_ci_route_contract(
            manifest,
            event="pull_request",
            files=["README.md", "docs/overview.md"],
        )
        self.assertEqual(docs_res["mode"], "merge-group-docs-only")
        self.assertEqual(
            docs_res["lanes"],
            {
                "governance": True,
                "lean_build": False,
                "docs_and_tools": False,
            },
        )

        merge_docs_res = _evaluate_org_ci_route_contract(
            manifest,
            event="merge_group",
            files=["README.md", "docs/overview.md"],
        )
        self.assertEqual(merge_docs_res["mode"], "merge-group-docs-only")
        self.assertEqual(
            merge_docs_res["lanes"],
            {
                "governance": True,
                "lean_build": False,
                "docs_and_tools": False,
            },
        )

        non_doc_res = _evaluate_org_ci_route_contract(
            manifest,
            event="pull_request",
            files=["FermixFormal/Basic.lean"],
        )
        self.assertEqual(non_doc_res["mode"], "pr-routed")
        self.assertTrue(non_doc_res["lanes"]["governance"])
        self.assertTrue(non_doc_res["lanes"]["lean_build"])
        self.assertFalse(non_doc_res["lanes"]["docs_and_tools"])

        for full_path in (
            ".github/ci-routes.json",
            ".github/workflows/lean_build.yml",
            ".github/workflows/guards.yml",
        ):
            full_res = _evaluate_org_ci_route_contract(
                manifest,
                event="pull_request",
                files=[full_path],
            )
            self.assertEqual(full_res["mode"], "full", full_path)
            self.assertTrue(all(full_res["lanes"].values()), full_path)

    def test_concrete_referenced_paths_exist(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        for rel in manifest["always_full_paths"]:
            self.assertTrue(
                (REPO_ROOT / rel).exists(),
                f"always_full_paths entry does not exist: {rel}",
            )

        for rel in manifest["known_top_level_paths"]:
            if rel == ".trae":
                # Excluded via sparse-checkout in isolated agent worktrees.
                continue
            self.assertTrue(
                (REPO_ROOT / rel).exists(),
                f"known_top_level_paths entry does not exist: {rel}",
            )

        for lane_name, lane_cfg in manifest["lanes"].items():
            for pattern in lane_cfg.get("patterns", []):
                if any(ch in pattern for ch in "*?[]"):
                    continue
                self.assertTrue(
                    (REPO_ROOT / pattern).exists(),
                    f"lane {lane_name!r} concrete pattern does not exist: {pattern}",
                )

    def test_lean_build_workflow_wires_ci_route(self) -> None:
        text = LEAN_WORKFLOW_PATH.read_text(encoding="utf-8")
        parsed = _check_unique_yaml_keys_stdlib(text)

        self.assertNotIn("merge_group", parsed["on_keys"])
        jobs = parsed["jobs"]
        self.assertEqual(jobs["route"]["name"], "CI Manifest Route")
        self.assertEqual(jobs["build"]["name"], "Build and Verify")
        self.assertNotIn("guards", jobs, "guards job must live only in guards.yml")
        self.assertNotIn("classify", jobs, "legacy classify job is retired")
        self.assertRegex(text, EXPECTED_CI_ROUTE_RE)
        self.assertNotIn(
            "if",
            jobs["build"],
            "build job must use step-level gating, not job-level if:",
        )
        self.assertEqual(jobs["build"]["needs"], "route")
        self.assertIn("fromJSON(needs.route.outputs.lanes_json).lean_build", text)
        self.assertIn("ROUTE_MODE: ${{ needs.route.outputs.mode }}", text)
        self.assertIn("ROUTE_REASON: ${{ needs.route.outputs.reason }}", text)
        self.assertNotIn(
            'echo "CI Manifest Route mode=${{ needs.route.outputs.mode }}', text
        )

        if yaml is not None:
            workflow = _load_yaml_unique_pyyaml(LEAN_WORKFLOW_PATH)
            triggers = workflow.get(True) or workflow.get("on")
            self.assertIsInstance(triggers, dict)
            self.assertNotIn("merge_group", triggers)
            pyyaml_jobs = workflow["jobs"]
            self.assertEqual(pyyaml_jobs["route"]["name"], "CI Manifest Route")
            self.assertEqual(pyyaml_jobs["build"]["name"], "Build and Verify")
            self.assertNotIn("guards", pyyaml_jobs)
            self.assertNotIn("classify", pyyaml_jobs)
            self.assertEqual(pyyaml_jobs["build"]["needs"], "route")
            self.assertNotIn("if", pyyaml_jobs["build"])


if __name__ == "__main__":
    unittest.main()
