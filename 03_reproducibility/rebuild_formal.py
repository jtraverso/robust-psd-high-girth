#!/usr/bin/env python3
"""Rebuild the pinned Lean source in a new workspace; do not modify this package."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--workspace", required=True, type=Path,
                        help="A new or empty directory outside this source package.")
    parser.add_argument("--dependency-cache", type=Path,
                        help="An existing .lake/packages directory; local project objects are not reused.")
    parser.add_argument("--get-cache", action="store_true",
                        help="Run the pinned Mathlib cache downloader.")
    parser.add_argument("--target", default="PSDHighGirth", help="Aggregate Lake target.")
    parser.add_argument("--audit", action="append",
                        help="Lean audit file relative to formal/; repeat as needed. Default: Audit.lean.")
    args = parser.parse_args()
    root = args.root.resolve()
    work = args.workspace.resolve()
    if work == root or work.is_relative_to(root):
        parser.error("The rebuild workspace must be outside the delivered package.")
    if work.exists() and any(work.iterdir()):
        parser.error("The rebuild workspace is not empty; choose a new directory.")
    source = root / "05_formalization"
    if not (source / "formal/lean-toolchain").is_file():
        parser.error("The formal source is incomplete.")
    work.mkdir(parents=True, exist_ok=True)
    copied = work / "05_formalization"
    shutil.copytree(source, copied, ignore=shutil.ignore_patterns(
        ".lake", ".git", "__pycache__", "*.olean", "*.ilean", "*.c.o", "*.pyc"))
    project = copied / "formal"
    logs = work / "logs"
    logs.mkdir()
    if args.dependency_cache:
        cache = args.dependency_cache.resolve()
        if not cache.is_dir():
            parser.error("The dependency cache directory does not exist.")
        (project / ".lake").mkdir()
        (project / ".lake/packages").symlink_to(cache, target_is_directory=True)
    wrapper = project / "lakew"
    if not wrapper.is_file():
        parser.error("Missing portable Lake wrapper.")
    wrapper.chmod(wrapper.stat().st_mode | 0o100)
    env = os.environ.copy()
    if env.get("PSD_LEAN_BIN"):
        env["PATH"] = env["PSD_LEAN_BIN"] + os.pathsep + env.get("PATH", "")
    commands = []
    report = {
        "scope": "Source reconstruction, aggregate compilation, and declared axiom audits.",
        "semantic_manuscript_correspondence_checked": False,
        "project_cache_reused": False,
        "dependency_cache_reused": bool(args.dependency_cache),
        "compiler_pin": (project / "lean-toolchain").read_text().strip(),
        "status": "RUNNING",
        "commands": commands,
    }

    def save() -> None:
        (work / "REBUILD_RECEIPT.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def run(name: str, command: list[str], cwd: Path = project) -> bool:
        log = logs / (name + ".log")
        start = time.monotonic()
        with log.open("w", encoding="utf-8") as output:
            completed = subprocess.run(command, cwd=cwd, env=env,
                                       stdout=output, stderr=subprocess.STDOUT)
        record = {"name": name, "command": command, "exit_code": completed.returncode,
                  "seconds": round(time.monotonic() - start, 3),
                  "log": str(log.relative_to(work)),
                  "sha256": hashlib.sha256(log.read_bytes()).hexdigest()}
        commands.append(record)
        save()
        print(json.dumps(record), flush=True)
        return completed.returncode == 0

    try:
        verifier = copied / "scripts/verify_sources.py"
        if verifier.is_file() and not run("source-integrity", ["python3", str(verifier)]):
            report["status"] = "FAIL"
            return 1
        if args.get_cache and not run("dependency-cache", [str(wrapper), "exe", "cache", "get"]):
            report["status"] = "FAIL"
            return 1
        if not run("compiler-version", [str(wrapper), "env", "lean", "--version"]):
            report["status"] = "FAIL"
            return 1
        compiler = (logs / "compiler-version.log").read_text()
        expected = report["compiler_pin"].split(":v")[-1]
        if f"version {expected}," not in compiler:
            report["status"] = "FAIL"
            report["error"] = "The compiler identity does not match lean-toolchain."
            return 1
        if not run("aggregate-build", [str(wrapper), "build", args.target]):
            report["status"] = "FAIL"
            return 1
        for index, audit in enumerate(args.audit or ["Audit.lean"], 1):
            path = (project / audit).resolve()
            if not path.is_relative_to(project) or not path.is_file():
                report["status"] = "FAIL"
                report["error"] = f"Missing or invalid audit file: {audit}"
                return 1
            if not run(f"axiom-audit-{index}", [str(wrapper), "env", "lean", audit]):
                report["status"] = "FAIL"
                return 1
        report["status"] = "PASS"
        report["publication_status"] = "Reproduction only. See the release metadata for publication status."
        return 0
    except (OSError, subprocess.SubprocessError) as exc:
        report["status"] = "FAIL"
        report["error"] = str(exc)
        return 1
    finally:
        save()
        print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    raise SystemExit(main())

