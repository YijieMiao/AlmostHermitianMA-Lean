"""Cross-reference the v2 TeX labels, compiled numbering and Lean declarations.

Run from the repository root after validation/run.sh. The TeX and AUX files
are local inputs. No manuscript text is copied into the output.
"""
from pathlib import Path
import argparse
import csv
import re

# The correspondence is editorial. These checks detect missing or renamed
# results and stale proof references. They do not interpret mathematical prose.
results = [
    ('1.1', 'thm:modulus', 'Numbered.theorem_1_1'),
    ('1.2', 'thm:B', 'Numbered.theorem_1_2 Numbered.no_solution_without_normalization AB.theorem_B_nonDini_at_center'),
    ('1.4', 'thm:main', 'Numbered.corollary_1_4'),
    ('1.5', 'thm:trace', 'Numbered.theorem_1_5_forward Numbered.theorem_1_5_iff Numbered.theorem_1_5_nonDini'),
    ('2.1', 'lem:compact', 'Abp.estimate_2_3_riemannian Abp.lemma_2_1'),
    ('2.2', 'lem:smoothing', 'AB.Front.simultaneous_approximation'),
    ('3.1', 'smooth', 'AB.Front.smooth_apriori AB.Auxiliary.graph_bounds AB.Front.smooth_hessian_of_compactness'),
    ('4.1', 'lem:log-largest', 'AB.Front.log_lower_support_real_exponent AB.Largest.Spectrum.support_on_frame_ball AB.Section41.fourth_uniform'),
    ('4.2', 'differential', 'AB.Auxiliary.finite_weighted_eigenvalue_from_geometry AB.gradient_inequality_in_columns'),
    ('6.1', 'lem:frozen-operator', 'TraceForward.gradient_of_prescribed_trace TraceForward.frozen_operator_on_manifold Frozen.op_lipschitz_symmetric'),
    ('6.2', 'lem:freeze', 'Numbered.theorem_1_5_forward TraceForward.global_forward TraceForward.local_forward TraceForward.pullback_modulus TwoPoint.trace_converse_sup'),
    ('6.3', 'prop:example', 'Flat.torus_controlled_operator Numbered.theorem_1_5_nonDini'),
    ('6.4', 'cor:fixedtrace', 'Numbered.theorem_1_5_iff'),
    ('7.1', 'lem:classical-unique', 'AH.solution_unique AB.Section71.log_segment AB.Section71.averaged_symbol'),
    ('7.2', 'cor:viscosity', 'AH.viscosity_iff_touch AH.viscosity_iff_solution_of_exists Numbered.theorem_1_1 Numbered.corollary_1_4'),
    ('7.3', 'cor:psh', 'PaperOne.corollary_7_3 PaperOne.corollary_7_3_holder PaperOne.corollary_7_3_holder_mean PaperOne.corollary_7_3_geometric_mean KahlerMass.normalized_volume_exists LocalPotential.cover_of_holomorphic BT.represents_iff_recursive BT.Radial.Kernel.radial_product'),
]
additional = [
    ('1 (dyadic estimate)', 'Numbered.dyadic_dini_bounds Numbered.dyadic_dini_iff'),
    ('4.2 (gradient lemma)', 'AB.gradient_inequality_in_columns'),
    ('4.4 (spectral interval)', 'SpectralCutoff.exists_operator SpectralCutoff.second_trace AB.Auxiliary.solve'),
    ('5 (comparison)', 'AB.SecondVariation.second_jacobi AB.Section51.corrected_acceleration AB.Section51.radial_variations AB.Section51.radial_sum AB.Lift.Patch.trace_bound AB.mixed_error AB.Section55.weak_hessian_limit AB.no_refinement'),
    ('8 (necessity)', 'AB.build_cutoffs_with_C1 AB.theorem_B_nonDini_at_center AB.theorem_B_effective AB.effective_nonDini_at_center'),
]

def require(cond, msg):
    if not cond:
        raise SystemExit(msg)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("tex", type=Path)
parser.add_argument("aux", type=Path)
parser.add_argument("--logs", type=Path, default=Path("audit/edition"))
args = parser.parse_args()
text = args.tex.read_text()
aux = args.aux.read_text()
srcs = re.findall(r'^\\begin\{(theorem|corollary|lemma|proposition)\}(?:\[.*?\])?\\label\{([^}]+)\}',text, re.M)
kinds = {label: kind for kind, label in srcs}
all_envs = re.findall(r'^\s*\\begin\{(theorem|corollary|lemma|proposition)\}', text, re.M)
require(len(srcs) == len(all_envs) == len(results) == len(kinds), "Numbered environment mismatch")
require(set(kinds) == {lab for _, lab, _ in results}, "TeX label mismatch")
require(text.count(r'\begin{gradineq}') == 1, "Missing gradient lemma")
log = (args.logs / "Statements.log").read_text()
checks = Path("validation/Statements.lean").read_text().splitlines()
records = []
for num, label, names in results:
    tag = r'\newlabel{' + label + '}{{' + num + '}{'
    found = [x for x in aux.splitlines() if x.startswith(tag)]
    require(len(found) == 1, f"Check numbering of {num} ({label})")
    page = found[0][len(tag):].split('}')[0]
    records.append((num, kinds[label], page, label, names))
records.extend((key, 'supplement', '', '', names) for key, names in additional)
entries = []
for num, kind, page, label, names in records:
    for name in names.split():
        full = 'MAKH.' + name
        for cmd in ('#check', 'assert_no_sorry', '#print axioms'):
            require(cmd + ' ' + full in checks, f"Missing {cmd} for {full}")
        require(f"'{full}' depends on axioms: " in log, "Missing report for " + full)
        entries.append([num, kind, page, label, full])
print(f"{len(results)} numbered results and {len(additional)} supplementary groups. {len(entries)} statement references.")
with (args.logs / "declarations.tsv").open() as f:
    decl = {r['name']: r for r in csv.DictReader(f, delimiter='\t')}
with (args.logs / "manuscript.tsv").open("w") as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['number', 'kind', 'page', 'TeX key', 'Lean declaration', 'file', 'line', 'axioms'])
    for row in entries:
        rec = decl[row[4]]
        name = rec['module'].replace('.', '/') + '.lean'
        require(Path(name).is_file() and int(rec['line']) > 0 and rec['kind'] == 'theorem', row[4])
        w.writerow(row + [name, rec['line'], rec['axioms']])
