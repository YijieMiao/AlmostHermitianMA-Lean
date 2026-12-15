#!/usr/bin/env python3
"""Check the DiniEndpoint declarations, including private auxiliaries.

Run after lake build --wfail. The kernel replay starts from the pinned
base project and external libraries. It never preloads an endpoint module.
"""
from collections import Counter
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
prefix = "DiniEndpoint"
modules = {prefix} | {f"{prefix}.{p.stem}" for p in (root / prefix).glob("*.lean")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
main = {"MAKH.AB.theorem_A_of_comparison", "MAKH.AB.theorem_B_of_comparison_and_cutoffs",
        "MAKH.ABSharp.limiting_obstruction", "MAKH.ABSharp.trace_hessian_diverge"}
audit = root / "audit"
audit.mkdir(exist_ok=True)


def run(name, *args):
    p = subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", *args],
                       cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", check=False)
    (audit / name).write_text(p.stdout, encoding="utf-8")
    if p.returncode:
        raise SystemExit(p.stdout[-3000:])
    return p.stdout.splitlines()


def check():
    lines = run("endpoint-axioms.log", "scripts/CollectEndpoint.lean")
    counts, rows = {}, []
    for line in lines:
        if line.startswith("MODULE\t"):
            _, m, n = line.split("\t")
            counts[m] = int(n)
        if line.startswith("DECL\t"):
            rows.append(json.loads(line.split("\t", 1)[1]))
    measured = Counter(dict.fromkeys(modules, 0))
    measured.update(r["module"] for r in rows)
    if set(counts) != modules or counts != dict(measured):
        raise SystemExit("Source and declaration counts differ")
    if not main.issubset({r["declaration"] for r in rows if r["kind"] == "theorem"}):
        raise SystemExit("Missing entry point")
    if any(not r["ok"] or r["kind"] == "axiom" or set(r["axioms"]) - allowed for r in rows):
        raise SystemExit("Unexpected axiom dependency")
    print(f"{len(rows)} declarations in {len(modules)} modules including the root")
    print("Axioms:", sorted({a for r in rows for a in r["axioms"]}))
    for r in rows:
        if r["declaration"] in main:
            print(r["declaration"], sorted(r["axioms"]))
    lines = run("endpoint-replay.log", "--run", "scripts/ReplayEndpoint.lean")
    replay = {}
    for line in lines:
        if line.startswith("replayed "):
            _, m, n = line.split()
            replay[m] = int(n)
    if counts != replay:
        raise SystemExit("Kernel replay counts differ from the collected module data")
    print(lines[-1])


if __name__ == "__main__":
    check()
