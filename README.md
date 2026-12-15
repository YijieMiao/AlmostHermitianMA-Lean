# Global Monge–Ampère estimates on almost Hermitian manifolds

Lean 4.36.0 formalization of the almost Hermitian Monge–Ampère estimates. The entry `MAKH` contains the main estimates. The entry `MAKH.OneChart` adds the local formulation for bounded Kähler potentials.

## Ordinary Dini data

The [DiniEndpoint library](DiniEndpoint/README.md) contains **partial formal proofs of Theorems A and B**. Its two main results are conditional on specific geometric constructions. The smooth auxiliary equations and their contact estimates remain to be realized in [SmoothComparison](DiniEndpoint/ABManifold.lean). The local non-Dini sequence still needs to be constructed in [Cutoffs](DiniEndpoint/ABCriterion.lean). The [verification record](Checks/DiniEndpoint.txt) covers the new library separately.

## Estimates in the preceding manuscript

The [verification report](VERIFICATION.md) describes the earlier numbering and hypotheses. The unconditional Hessian estimate in that version uses the square-root Dini condition, or ordinary Dini continuity together with a trace cap.

| Revised paper | Proof | Check |
|---|---|---|
| 1.1 | [Hölder data](MAKH/PaperHolder.lean) | [Expanded equation](scripts/OriginalHolder.lean) |
| 1.2 | [Dini estimates](MAKH/PaperDini.lean) and [common modulus](MAKH/MainDiniChart.lean) | [Expanded equation and mixed trace](scripts/OriginalDini.lean) |
| 1.3(1) | [Prescribed trace and mixed exterior power](MAKH/PaperTrace.lean) | [Compact chart sets](Tests/PaperTrace.lean) |
| 1.3(2) | [Flat criterion and sequence in operator norm](MAKH/TorusOperator.lean) | [Criterion](Tests/TorusOperator.lean) |
| §4.6 | [Quantitative scale bound](MAKH/PeakRadius.lean) and [application](MAKH/AccelExact.lean) | [Averaged inequality](Tests/PeakRadius.lean) |
| 6.3 | [Local Kähler potentials](MAKH/OneChart.lean) | [Mean normalization](Tests/CoverMean.lean) |

## Supplement to the revised paper

The [preceding snapshot](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/fef60f4d66446c7a1f0b641daa517d9f25615267) contains 2,352 Lean files. The main project, tests, scripts and vendored sources account for 2,348. Four [standalone files](SectionChecks/README.md) check 64 scalar identities and inequalities associated with Sections 3–6. Each file imports only Lean.

Run `python3 scripts/check_sections.py` to check all four files without building the main project. The [verification records](Checks/README.md) include the axiom reports and the dependency paths for the revised statements.

## Earlier v6 numbering

The next table retains the statement numbers of the original formalization.

| Statement | Proof | Public test |
|---|---|---|
| 1.1 | [Exact Hölder estimate and unique solution](MAKH/PaperHolder.lean) | [Call](Tests/PaperHolder.lean) |
| 1.2 | [Two Dini thresholds and the common modulus](MAKH/PaperDini.lean) | [Call](Tests/PaperDini.lean) |
| 2.1 | [Uniform modulus](MAKH/AbpTheorem.lean) | [Call](Tests/CompactPaper.lean) |
| 2.2 | [Scale lemma](MAKH/Gauge.lean) | [Call](Tests/Gauge.lean) |
| 2.3 | [Two-point comparison](MAKH/TwoPointFull.lean) | [Call](Tests/TwoPointFull.lean) |
| 3.1 | [Maximization](MAKH/MaxBaseLemma.lean) | [Call](Tests/MaxBaseLemma.lean) |
| 3.3 | [Transport and matrix comparison](MAKH/AccelPeak.lean) | [Call](Tests/AccelPeak.lean) |
| 3.4 | [Variance at a maximizing pair](MAKH/AccelSpread.lean) | [Call](Tests/AccelSpread.lean) |
| 4.1 | [Trace and real Hessian estimates](MAKH/TraceForwardLemma.lean) | [Call](Tests/TraceForward.lean) |
| 4.2 | [Viscosity and classical solutions](MAKH/ViscFromAHDini.lean) | [Call](Tests/ViscFromAHDini.lean) |
| 4.3 | [A bounded potential in local charts](MAKH/OneChart.lean) | [Call](Tests/OneChart.lean) |
| 5.1 | [A fixed product torus](MAKH/Torus.lean) | [Call](Tests/Torus.lean) |
| 5.2 | [Criterion under a prescribed trace bound](MAKH/MainTorusData.lean) | [Call](Tests/MainTorusData.lean) |

The proofs use [viscosity interior regularity](MAKH/ViscEK.lean), [the a priori estimate at the maximum](MAKH/AccelExact.lean) and [smooth solvability](MAKH/CTWRealSolve.lean). Corollary 4.3 (now 6.3) takes the local potential description of a bounded plurisubharmonic solution, with one suitable chart near each point. It uses local measures defined by decreasing smooth approximations. It compares with a strictly positive classical solution. The independent proof does not establish the general Błocki uniqueness theorem for two arbitrary bounded potentials with a common singular measure.

## Reproduce

Use the pinned toolchain and dependencies. The audit scripts use Python 3.10 or later and GNU sha256sum. The first run needs network access for package sources and the Mathlib cache.

```sh
python3 scripts/check_sections.py
lake exe cache get
lake build --wfail
lake build +TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation --wfail
python3 scripts/check_endpoint.py
python3 scripts/check_axioms.py
python3 scripts/check_manuscript.py
lake test --wfail
lake test
python3 scripts/check_original.py
python3 scripts/vendor_audit.py
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true --run scripts/ReplayProject.lean
```

The independent checks [OriginalHolder](scripts/OriginalHolder.lean) and [OriginalDini](scripts/OriginalDini.lean) expand the exterior-power equation and the data bounds. The selected Tau Ceti modules retain their [original license](vendor/LICENSE) and [source attribution](vendor/README.md).
