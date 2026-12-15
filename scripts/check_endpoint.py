#!/usr/bin/env python3
"""Check the DiniEndpoint declarations, including private auxiliaries.

Run after lake build --wfail. The kernel replay starts from the pinned
base project and external libraries. It never preloads an endpoint module.
"""
from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
prefix = "DiniEndpoint"
modules = {prefix} | {f"{prefix}.{p.stem}" for p in (root / prefix).glob("*.lean")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
main = {"MAKH.AB.theorem_A", "MAKH.AB.theorem_B", "MAKH.AB.smooth_comparison",
        "MAKH.AB.Auxiliary.graph_bounds", "MAKH.AB.build_cutoffs",
        "MAKH.AB.theorem_B_nonDini", "MAKH.AB.theorem_B_necessity",
        "MAKH.AB.uniform_gauge", "MAKH.AB.Lift.uniform_patch",
        "MAKH.AB.theorem_A_of_comparison", "MAKH.AB.theorem_B_of_comparison_and_cutoffs",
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


def check_paths(rows):
    """Require paths from the final theorems to the geometric proofs."""
    targets = {
        "MAKH.AB.theorem_A": (
            "MAKH.AB.Auxiliary.graph_bounds", "MAKH.AB.Lift.uniform_patch",
            "MAKH.AB.unitary_patch", "MAKH.AB.DiagonalGauge.lift_end",
            "MAKH.AB.uniform_gauge", "MAKH.AB.Largest.weighted_support",
            "MAKH.AB.DiagonalGauge.high_diff", "MAKH.AB.Auxiliary.solve",
            "MAKH.AB.Auxiliary.chain_exists", "MAKH.AB.Auxiliary.endpoint",
            "MAKH.AB.Auxiliary.Regime.path_decrease",
            "MAKH.AB.Auxiliary.ComparisonPoint.contact_of_graph"),
        "MAKH.AB.theorem_B": (
            "MAKH.AB.smooth_comparison", "MAKH.AB.Auxiliary.graph_bounds",
            "MAKH.AB.smooth_data", "MAKH.AB.build_cutoffs",
            "MAKH.ABSharp.uniform_fields", "MAKH.ABSharp.choose_scales",
            "MAKH.ABSharp.ChartErrors.cutoffs", "MAKH.ABSharp.limiting_obstruction",
            "MAKH.ABSharp.trace_hessian_diverge", "MAKH.AB.theorem_B_nonDini"),
    }
    graph = defaultdict(set)
    for row in rows:
        graph[row["declaration"]].update(row["uses"])
    for start, required in targets.items():
        paths = {start: [start]}
        queue = deque([start])
        while queue:
            name = queue.popleft()
            for used in sorted(graph[name]):
                if used in graph and used not in paths:
                    paths[used] = paths[name] + [used]
                    queue.append(used)
        for end in required:
            if end not in paths:
                raise SystemExit(f"Missing dependency path from {start} to {end}")
            print(" -> ".join(paths[end]))
        print(f"Checked {len(required)} dependency paths from {start}")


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
    check_paths(rows)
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
