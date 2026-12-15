"""Check the unchanged external sources and all their kernel declarations."""
import csv, json, os, subprocess, sys, collections
from pathlib import Path
root=Path(__file__).resolve().parents[1]
os.chdir(root)
subprocess.run(['shasum','-a','256','-s','-c','files.sha256'],cwd='vendor',check=True)
mods={'.'.join(p.relative_to('vendor').with_suffix('').parts) for p in Path('vendor').rglob('*.lean')}
files={'.'.join(Path(p.split('  ')[1]).with_suffix('').parts) for p in Path('vendor/files.sha256').read_text().splitlines()}
assert files==mods
out=Path('audit')
out.mkdir(exist_ok=True)
def verify(module, log):
    with log.open('wb') as f:
        p=subprocess.run(['lake','env','lean','-DwarningAsError=true',module],stdout=f,stderr=subprocess.STDOUT)
    if p.returncode:
        print(log.read_text()[-1100:])
        raise SystemExit(p.returncode)
log=out/'vendor-full.jsonl'
verify('scripts/CollectVendor.lean',log)
rows=[]; counts={}
for l in log.read_text().splitlines():
    if l.startswith('MODULE\t'):
        _,mod,n=l.split('\t')
        counts[mod]=int(n)
    elif l.startswith('DECL\t'):
        rows.append(json.loads(l[5:]))
    else:
        raise ValueError(l[:150])
assert mods==set(counts)
assert collections.Counter(r['module'] for r in rows)==collections.Counter(counts)
assert all(r['ok'] and set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} for r in rows)
pub=[r for r in rows if not r['private']]
with (out/'vendor.tsv').open('w') as fh:
    w=csv.writer(fh,delimiter='\t',lineterminator='\n')
    w.writerow(['module','declaration','private','line','axioms','status'])
    for r in rows:
        w.writerow([r['module'],r['declaration'],r['private'],r['line'],','.join(r['axioms']),'PASS'])
log.unlink()
check=out/'VendorChecks.lean'
with check.open('w') as f:
    print('import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled\nimport TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov\nimport TauCeti.Analysis.PDE.Regularity.KrylovSafonov.WeakHarnack\nimport TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment\nimport TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel\nimport TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation\nimport TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation\nimport TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic\nimport TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic\nimport TauCeti.Analysis.Convex.Alexandrov\nimport TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound\nimport TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1\nimport TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support\nimport TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart\nimport TauCeti.Analysis.Sobolev.RellichKondrachov\nimport TauCeti.Analysis.Sobolev.W1p.LocalCompactness\nimport TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz\nimport TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow\nimport TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow\nimport TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes\nimport TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity\nimport Mathlib.Util.AssertNoSorry\nset_option linter.auxLemma false\n',file=f)
    for r in pub:
        print('assert_no_sorry '+r['declaration']+'\n#print axioms '+r['declaration'],file=f)
verify(check,out/'vendor-assert.log')
r={'modules':len(counts),'kernel':len(rows),'public':len(pub),'private':len(rows)-len(pub),'source_public':sum(bool(r['line']) for r in pub),'assert_no_sorry':len(pub),'print_axioms':len(pub)}
(out/'vendor-counts.json').write_text(json.dumps(r,indent=2)+'\n')
print(r)
