"""Check the formal proof dependencies used in the revised manuscript.

Run check_axioms.py first. The edges include the types and proof terms reported
by Lean. This checks inclusion of actual declarations, not the English prose.
"""
import csv
import hashlib
import json
from collections import defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUDIT = ROOT / "audit"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Use full Lean names after the shared project prefix. The three radius
# lemmas must actually occur below both main theorems.
RADIUS = (
    "Manuscript.hessian_radius_window",
    "Manuscript.peak_radius_small",
    "Manuscript.uniform_peak_bound",
    "Profile.lemma_3_4_at_peaks",
    "Profile.scale_on_manifold",
)
CHECKS = [
    ("1.1", "PaperOne.theorem_1_1", RADIUS + (
        "Sharp.exact_intrinsic_atlas", "Frozen.holder_of_smooth_trace",
        "CTW.smooth_exists", "AH.solution_unique")),
    ("1.2", "PaperOne.theorem_1_2", RADIUS + (
        "TwoPoint.dini_c1", "PaperOne.root_dini_viscosity", "CTW.smooth_exists")),
    ("1.2, chart", "PaperOne.root_dini_chart_modulus", (
        "PaperOne.root_dini_pullback_modulus", "Profile.uniform_smooth_estimate_exact")),
    ("1.3(1), trace", "PaperOne.trace_iff_mixed_power", (
        "CTW.LogVariation.to_wedge", "TwoPoint.trace_exists")),
    ("1.3(1)", "PaperOne.theorem_1_3_prescribed_trace", (
        "TraceForward.global_forward", "TraceForward.pullback_modulus",
        "ViscIsometry.frozen_pde", "Frozen.classical_ek_full")),
    ("1.3(2)", "Flat.prescribed_trace_operator_iff", (
        "Flat.prescribed_trace_no_data_smooth_iff", "Flat.torus_operator_bounds")),
    ("1.3(2), sequence", "Flat.torus_controlled_operator", (
        "Flat.torus_controlled", "Flat.torus_operator_pointwise")),
    ("4.6", "Profile.uniform_smooth_estimate_exact", RADIUS),
    ("6.2", "PaperOne.root_dini_viscosity", ("AH.solution_unique",)),
    ("6.3, Dini", "PaperOne.kahler_cover", ("PaperOne.kahler_cover_identify",)),
    ("6.3, mean", "PaperOne.kahler_cover_holder_mean", (
        "PaperOne.BoundedLineCover.translate", "PaperOne.kahler_cover_holder",
        "AH.solution_mean_estimates")),
]


def collect():
    with (AUDIT / "axioms.tsv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    for row in rows:
        used = set(row["axioms"].split(", ")) - {""}
        if used - AXIOMS or row["status"] != "PASS" or row["kind"] == "axiom":
            raise ValueError(row["declaration"])
    public = {r["declaration"]: r for r in rows if r["visibility"] == "public"
              and r["origin"] == "source" and r["kind"] == "theorem"}
    edges = defaultdict(set)
    with (AUDIT / "lean-edges.tsv").open(encoding="utf-8") as handle:
        for edge in csv.DictReader(handle, delimiter="\t"):
            if edge["scope"] == "project":
                edges[edge["declaration"]].add(edge["direct_dependency"])
    return public, edges


def main():
    public, edges = collect()
    results = []
    for label, short, req in CHECKS:
        root = "MAKH." + short
        row = public[root]
        # Keep a shortest path to each dependency for inspection.
        previous = {root: None}
        pending = deque([root])
        while pending:
            name = pending.popleft()
            for dep in sorted(edges.get(name, ())):
                if dep not in previous:
                    previous[dep] = name
                    pending.append(dep)
        needed = ["MAKH." + key for key in req]
        missing = set(needed) - previous.keys()
        if missing:
            raise ValueError(f"{root} missing {sorted(missing)}")
        paths = {}
        for key in needed:
            path = [key]
            while path[-1] != root:
                path.append(previous[path[-1]])
            paths[key] = path[::-1]
        source = Path(*row["module"].split(".")).with_suffix(".lean")
        results.append(dict(paper=label, theorem=root, file=source.as_posix(),
                            line=int(row["line"]), axioms=row["axioms"],
                            sha256=hashlib.sha256((ROOT / source).read_bytes()).hexdigest(),
                            checked_dependencies=needed, paths=paths))
        print(f"{label}  {root}  PASS")
    (AUDIT / "manuscript.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
