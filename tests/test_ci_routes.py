"""Unit tests for .github/ci-routes.json and CI Manifest Router wiring."""

from __future__ import annotations

import json
from pathlib import Path
import re
import unittest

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


class TestCiRoutes(unittest.TestCase):
    def test_manifest_schema_and_structure(self) -> None:
        manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        self.assertEqual(manifest.get("schema"), "fermix-ci-routes-v1")
        self.assertEqual(
            manifest.get("always_full_events"),
            ["push", "merge_group", "workflow_dispatch"],
        )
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
