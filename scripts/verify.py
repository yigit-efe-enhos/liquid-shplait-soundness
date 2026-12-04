#!/usr/bin/env python3
"""Rebuild the entire project, audit axioms, and check rejection of False.

Usage: python3 scripts/verify.py [--lake /absolute/path/to/lake]
Only Python's standard library and the pinned Lean/Lake installation are needed.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--lake", default="lake")
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
logs = root / "logs"
logs.mkdir(exist_ok=True)
env = dict(os.environ, NO_COLOR="1", CLICOLOR="0")
results = []
summary_path = logs / "verification.json"
if summary_path.exists():
    summary_path.unlink()

def run(label, command, expected=0):
    p = subprocess.run(command, cwd=root, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / f"{label}.txt").write_text(
        "$ " + " ".join(command) + "\n" + p.stdout + f"\nEXIT_CODE={p.returncode}\n")
    passed = p.returncode == expected
    results.append({"check": label, "exit_code": p.returncode, "passed": passed})
    print(f"{label}: {'PASS' if passed else 'FAIL'}")
    if not passed:
        raise SystemExit(p.stdout)
    return p.stdout

version = run("toolchain", [args.lake, "env", "lean", "--version"])
pin = (root / "lean-toolchain").read_text().strip().split(":v")[-1]
if not version.startswith(f"Lean (version {pin},"):
    raise SystemExit(f"Expected the pinned Lean {pin} toolchain")
run("clean", [args.lake, "clean"])
run("build", [args.lake, "build"])
run("demo", [args.lake, "env", "lean", "--run", "Demo.lean"])
audit = run("axioms", [args.lake, "env", "lean", "Audit.lean"])
allowed = {"propext", "Classical.choice", "Quot.sound"}
requested = re.findall(r"^#print axioms (\S+)$", (root / "Audit.lean").read_text(), re.MULTILINE)
reported = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    audit, re.MULTILINE,
)
if not requested or [name for name, _ in reported] != requested or len(set(requested)) != len(requested):
    raise SystemExit("Missing, unexpected, or duplicate theorem in axiom audit; inspect logs/axioms.txt")
observed = {item.strip() for _, group in reported for item in group.split(",") if item.strip()}
if not observed <= allowed:
    raise SystemExit(f"Unexpected axioms: {observed - allowed}")

sources = []
for directory, subdirs, files in os.walk(root):
    subdirs[:] = [name for name in subdirs if name not in {".lake", ".git"}]
    sources.extend(Path(directory) / name for name in files if name.endswith(".lean"))
sources.sort()
forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|trace_state)\b")
hits = []
for path in sources:
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if forbidden.search(line):
            hits.append(f"{path.relative_to(root)}:{i}:{line}")
(logs / "source-audit.txt").write_text(
    f"Scanned {len(sources)} Lean source files for admission, axiom, unsafe and native-evaluation markers.\n" +
    ("\n".join(hits) if hits else "No matches.\n") +
    "Observed transitive theorem axioms: " + ", ".join(sorted(observed)) + "\n")
if hits:
    raise SystemExit("Forbidden marker found; inspect logs/source-audit.txt")

with tempfile.TemporaryDirectory(prefix="liquid-negative-") as tmp:
    bad = Path(tmp) / "RejectFalse.lean"
    bad.write_text("import LiquidShplait\nexample : False := by decide\n")
    rejection = run("reject-false", [args.lake, "env", "lean", str(bad)], expected=1)
    if not re.search(r"Tactic `decide` proved that the proposition\s+False\s+is false", rejection):
        raise SystemExit("Negative check failed for an unexpected reason")

manifest = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sources}
(logs / "checked-sources.json").write_text(json.dumps(manifest, indent=2) + "\n")
summary = {"checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "toolchain": version.strip(), "checks": results,
           "lean_files": len(sources), "axioms": sorted(observed),
           "theorem_audits": len(reported),
           "source_marker_scan_passed": not hits}
summary_path.write_text(json.dumps(summary, indent=2) + "\n")
print("All checks passed; build and axiom logs written to logs/.")
