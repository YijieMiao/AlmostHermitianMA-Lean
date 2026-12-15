"""Trace references in declaration values. Retain full names along each path."""
import collections
import json
import sys
from pathlib import Path

common = {
    "4.1": """AB.Cov.third_swap AB.Cov.fourth_first AB.Cov.fourth_middle
        AB.Cov.fourth_exchange AB.Cov.curvature_slope GeoPath.curvature_bound
        AB.uniform_gauge AB.uniform_geo AB.Largest.normal_exists AB.Largest.weighted_support
        AB.DiagonalGauge.log_high""",
    "4.2": """AB.DiagonalGauge.bochner_entry AB.DiagonalGauge.bochner_error
        AB.DiagonalGauge.L_speed AB.DiagonalGauge.phase_lower AB.DiagonalGauge.high_diff
        AB.Auxiliary.Regime.path_decrease AB.Auxiliary.chain_exists AB.Auxiliary.solve
        AB.Auxiliary.endpoint""",
    "5.1": """AB.Auxiliary.graph_bounds AB.Lift.uniform_patch AB.unitary_patch
        AB.Lift.gap_slope AB.Lift.Patch.trace_bound AB.DiagonalGauge.lift_time
        AB.DiagonalGauge.lift_end AB.Auxiliary.ComparisonPoint.stationary
        AB.Auxiliary.ComparisonPoint.contact_of_graph AB.Auxiliary.ComparisonPoint.entries
        AB.vertical_comparison AB.mixed_error""",
    "Auxiliary": """TwoPoint.dini_c1 Profile.uniform_smooth_estimate_exact CTW.smooth_exists
        AB.Auxiliary.scaled_of_graph"""
}
extra_b = {"8": """AB.smooth_comparison AB.smooth_data AB.build_cutoffs ABSharp.uniform_fields
    ABSharp.choose_scales ABSharp.ChartErrors.cutoffs ABSharp.limiting_obstruction
    ABSharp.trace_hessian_diverge AB.theorem_B_nonDini"""}
graph = collections.defaultdict(set)
source = {}
for line in Path(sys.argv[1]).read_text().splitlines():
    row = json.loads(line)
    graph[row['id']].update(row['valueUses'])
    source[row['id']] = row['module']
targets73 = {"7.3": """LocalPotential.cover_of_holomorphic LocalPotential.potential_germ
    LocalPotential.solve_direction BT.decreasing_of_submean
    BT.represents_iff_recursive BT.Represents.recursion BT.mixed_iff_contraction
    BT.equal_on_smooth_tests BT.exists_unique_mixed PaperOne.recursive_iff_bounded
    PaperOne.kahler_product_dini KahlerMass.balanced_iff_unit"""}
for number, root in [('1.1', 'Numbered.theorem_1_1'), ('1.2', 'Numbered.theorem_1_2'),
                      ('7.3', 'PaperOne.corollary_7_3')]:
    theorem='MAKH.'+root
    checks={**common, **(extra_b if number == '1.2' else {})} if number != '7.3' else targets73
    paths = {theorem: [theorem]}
    q = collections.deque([theorem])
    while q:
        v = q.popleft()
        for w in sorted(graph[v]):
            if w in graph and w not in paths:
                q.append(w)
                paths[w] = paths[v] + [w]
    count = 0
    for part, targets in checks.items():
        if number != '7.3':
            targets = targets.replace("TwoPoint.dini_c1", "AB.Front.ratio_small_of_compactness")
            targets = targets.replace("AB.Auxiliary.scaled_of_graph", "AB.Auxiliary.regularized_chains TwoPoint.global_estimates")
            targets = targets.replace("AB.smooth_comparison", "AB.Front.smooth_hessian_of_compactness")
        for name in targets.split():
            k = 'MAKH.' + name
            if k not in paths:
                raise SystemExit("Missing proof path: " + theorem + " -> " + k)
            print(f'{part} | {source[k]} | ' + ' -> '.join(paths[k]))
            count += 1
    print(f'Checked {count} paths from result {number} in declaration values.')
