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
    "Auxiliary": """AB.Front.ratio_small_of_compactness Profile.uniform_smooth_estimate_exact CTW.smooth_exists
        AB.Auxiliary.regularized_chains TwoPoint.global_estimates"""
}
extra_b = {"8": """AB.Front.smooth_hessian_of_compactness AB.smooth_data AB.build_cutoffs ABSharp.uniform_fields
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
# These are references in proof values. Results checked independently are
# listed under their own roots, without requiring an artificial dependency.
extra_b['8'] += """ Numbered.no_solution_without_normalization
    CTW.normalize_equation_two AB.theorem_B_nonDini_at_center AB.build_cutoffs_with_C1"""
common['2'] = 'Abp.estimate_2_3_riemannian'
roots = [
    ('1.1', 'Numbered.theorem_1_1', common),
    ('1.2', 'Numbered.theorem_1_2', {**common, **extra_b}),
    ('1.4', 'Numbered.corollary_1_4', {'1.4': 'PaperOne.theorem_1_1 PaperOne.dataBound_iff AH.solution_unique'}),
    ('1.5(i)', 'Numbered.theorem_1_5_forward', {'6.2': """TraceForward.pullback_modulus
        TraceForward.local_forward TraceForward.global_forward Frozen.local_chain
        TwoPoint.trace_converse_sup"""}),
    ('1.5(ii)', 'Numbered.theorem_1_5_iff', {'6.4': 'Flat.prescribed_trace_operator_iff Flat.torus_controlled'}),
    ('6.3', 'Numbered.theorem_1_5_nonDini', {'6.3': 'Flat.torus_controlled_operator'}),
    ('3.1', 'AB.Front.smooth_apriori', {'3-5': """AB.Front.smooth_hessian_of_compactness
        AB.Auxiliary.solve AB.Auxiliary.graph_bounds AB.Auxiliary.regularized_chains"""}),
    ('4.4', 'SpectralCutoff.exists_operator', {'4.4': """SpectralCutoff.exists_cutoff
        SpectralCutoff.first SpectralCutoff.concave SpectralCutoff.elliptic"""}),
    ('4.4-second', 'SpectralCutoff.second_trace', {'4.4': 'SpectralCutoff.second'}),
    ('6.1', 'TraceForward.frozen_operator_on_manifold', {'6.1': """TraceForward.gradient_of_prescribed_trace
        AH.potential_bounds Frozen.window_of_sup_trace GeoPath.uniform_cost Frozen.local_trace_data
        Frozen.op_concave Frozen.op_elliptic Frozen.op_lipschitz_symmetric Frozen.op_variation"""}),
    ('7.3', 'PaperOne.corollary_7_3', targets73),
    ('7.3-mean', 'PaperOne.corollary_7_3_geometric_mean', {'7.4': """KahlerMass.normalized_volume_exists
        PaperOne.corollary_7_3_holder_mean"""}),
    ('8', 'AB.theorem_B_effective', {'8': 'ABSharp.limiting_obstruction_scale'}),
]
for number, root, checks in roots:
    theorem = 'MAKH.' + root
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
        for name in targets.split():
            k = 'MAKH.' + name
            if k not in paths:
                raise SystemExit("Missing proof path: " + theorem + " -> " + k)
            print(f'{part} | {source[k]} | ' + ' -> '.join(paths[k]))
            count += 1
    print(f'Checked {count} paths from result {number} in declaration values.')
    excluded = []
    if number in ('6.1', '1.5(i)'):
        excluded += ['Numbered.theorem_1_1', 'AB.Front.smooth_apriori',
                     'AB.Front.smooth_hessian_of_compactness', 'AB.Auxiliary.solve']
    if number == '6.1':
        excluded += ['TwoPoint.global_estimates', 'TwoPoint.dini_c1']
    for name in excluded:
        k = 'MAKH.' + name
        if k in paths:
            raise SystemExit('Unexpected dependency: ' + ' -> '.join(paths[k]))
        print(f'Excluded {k} from the project proof graph of {theorem}.')
