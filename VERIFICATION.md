# Formal verification of the revised Monge–Ampère estimates

[Statement tests](Tests) · [Dependency checks](scripts/check_manuscript.py) · [Reproduction](#reproduction)

**Scope.** The three theorems in this report use the numbering and hypotheses of the [preceding version](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/fef60f4d66446c7a1f0b641daa517d9f25615267). The new [ordinary Dini results](DiniEndpoint/README.md) are proved in [ABTheorems](DiniEndpoint/ABTheorems.lean) under the manuscript hypotheses, with separate [statement tests](Tests/DiniEndpoint.lean) and [kernel, dependency and axiom checks](Checks/DiniEndpoint.txt). The numerical counts below refer to the earlier library.

The formal results establish the mathematical conclusions under the hypotheses in their types. The prose, the interpretation of the analytic definitions, and the correspondence with the cited literature were reviewed separately. In particular, the proof of the prescribed exponent in Lean is independent of the appeal to Chu in §6.2.

## What the main statements say

| Paper | Lean statement | Scope |
|---|---|---|
| Theorem 1.1 | [PaperOne.theorem_1_1](MAKH/PaperHolder.lean) and [expanded test](scripts/OriginalHolder.lean) | The atlas precedes the exponent and data bound. The result includes uniqueness of the normalized pair, the sum norm, both form inequalities, and pointwise bounds on the jets and Hölder quotients. |
| Theorem 1.2 | [PaperOne.theorem_1_2](MAKH/PaperDini.lean), [root_dini_chart_modulus](MAKH/MainDiniChart.lean) and [expanded test](scripts/OriginalDini.lean) | Dini gradient bound, square-root Dini Hessian and trace bounds, existence and uniqueness. The second declaration gives a single modulus for **all** pairs in a compact chart set. The expanded test checks the mixed exterior power formula directly. |
| Theorem 1.3(1) | [PaperOne.theorem_1_3_prescribed_trace and trace_iff_mixed_power](MAKH/PaperTrace.lean) and [test](Tests/PaperTrace.lean) | Under a fixed trace cap, the Dini bound and common modulus apply to smooth solutions. The converse constant is independent of the data and trace cap. |
| Theorem 1.3(2) | [Flat.prescribed_trace_operator_iff and torus_controlled_operator](MAKH/TorusOperator.lean) and [test](Tests/TorusOperator.lean) | Sharpness on the fixed flat product in the metric operator norm. The same sequence has bounded density data, form and gradient bounds, a prescribed trace cap and diverging real Hessians. |
| Lemma 6.1 and Corollary 6.2 | [Classical uniqueness](MAKH/AlmostUnique.lean) and [viscosity identification](MAKH/ViscFromAHDini.lean) | The comparison includes the normalizing constant. The lower-test convention is restricted to the closed positive cone. |
| Corollary 6.3 | [kahler_cover, kahler_cover_holder and kahler_cover_holder_mean](MAKH/OneChart.lean) and [zero-mean test](Tests/CoverMean.lean) | Local line submean inequalities and a local measure representation are part of the input. The estimate for the centered potential holds for any probability measure. |

The [classical equation](MAKH/AlmostEquation.lean) uses real exterior powers, positivity and supremum zero. [IsDataModulus](MAKH/Modulus.lean) includes the right limit at zero and the radius restriction. The [coordinate norm](MAKH/AscoliApprox.lean) is the supremum of the sum of the value and two derivative norms, plus the sum of scalar Hölder seminorms. The [intrinsic Hessian norm](MAKH/TraceConverseNorm.lean) is the operator norm of the covariant derivative of the gradient. The Hölder theorem uses a real Euclidean model of dimension $2n$, with $n\ge2$, and chooses a finite cover before the data. The equivalence of fixed choices of coordinate norms is used in the paper.

## Proof correspondence

### Sections 2 and 3

The intermediate results are the [relative contact estimate](MAKH/AbpTheorem.lean), [distance variation](MAKH/MovingIndex.lean), [endpoint acceleration](MAKH/AccelExp.lean), [choice of scale](MAKH/Gauge.lean), [smoothing](MAKH/MollifyData.lean), [two-point estimates](MAKH/TwoPointFull.lean), [reflection](MAKH/QuotientReflection.lean) and [maximization](MAKH/MaxBaseLemma.lean). The [compactness argument](MAKH/ProfileWeakAttain.lean) still uses a maximizing sequence for a single solution. The [exchange](MAKH/ProfileExchange.lean) and [interval](MAKH/ProfileInterval.lean) arguments address regularity of the displacement. Several of these files retain the earlier v6 numbering.

### Section 4

The proof uses [paired variation](MAKH/PairedDeficit.lean), [absorption](MAKH/PairedAbsorb.lean), [comparison](MAKH/AccelPeak.lean), [variance](MAKH/AccelSpread.lean) and [integration along a maximizing curve](MAKH/ProfileEnd.lean). In some of the paired-variation code the symbol $q$ stands for $rp'$. In the paper $q=rp'+p^2-p$.

The new [radius estimates](MAKH/PeakRadius.lean) are used in [uniform_smooth_estimate_exact](MAKH/AccelExact.lean). An interval is fixed where $\Omega(t)+t\le1$ and $\exp(-I(t))\ge2/3$. The cost bound places $r$ in that interval. The estimate $\theta(r)\le2 C_R\sqrt{\Omega(r)+r}$ excludes $r<\bar r$ with $\bar r$ chosen before the solution. For a large peak, $m>K/2$, $W\ge w_*$ and $Lr\le C_1$ give $K\le 3C_1/(w_*\bar r)$. The theorem also handles peaks below the threshold.

The manuscript shrinks the admissible displacement radius. Lean can keep the chart radius and use a smaller scale window inside it, enforced by the peak threshold. The proof uses $C_1=\max(G,4G_1)$ and a threshold $k+1$ to allow the strict hypothesis $k<K$. These data-dependent enlargements preserve the order of quantifiers. [Tests](Tests/PeakRadius.lean) also start from the averaged remainder inequality. The [flat calculation and other auxiliary checks](MAKH/ManuscriptEstimates.lean) are separate lemmas.

### Sections 5 and 6

The logarithmic derivative in [TraceDensity](MAKH/TwoPointTrace.lean) is equivalent to $n\,\omega_\varphi\wedge\chi^{n-1}=\tau\chi^n$ by the [first variation](MAKH/CTWIdentity.lean) and [trace equivalence](MAKH/PaperTrace.lean). This equivalence allows distinct $\chi$ and $\omega_g$. For the Dini implication, see the [frozen operator](MAKH/FrozenOperator.lean), [defect estimate](MAKH/FrozenEstimate.lean), [local PDE](MAKH/ViscIsometry.lean), [interior estimates](MAKH/ViscEK.lean) and [pullback modulus](MAKH/TraceForwardPullback.lean). The [torus construction](MAKH/Torus.lean) and [criterion](MAKH/MainTorusData.lean) originally use the Hilbert–Schmidt norm. The new [operator-norm proof](MAKH/TorusOperator.lean) uses the orthonormal frame with the metric factor $1/\sqrt2$ and proves $\|H\|_{\rm op}\le |H|_{\rm HS}\le \sqrt{2n}\|H\|_{\rm op}$. The necessity assertion is restricted to the stated class with $K_F>0$ and $T_0>n$.

The paper applies [Chu, Theorem 1.1](https://arxiv.org/pdf/1410.3354v3#page=2) to the full potential with log-density $F_j+b_j-G_0$ and additive form $\omega_g$. The [local normalization identities](MAKH/ChuNormalization.lean) explain the factor in [TWWY §2](https://arxiv.org/pdf/1402.0554v2#page=14). Lean proves the exponent for the present problem by [small oscillation on a fixed atlas](MAKH/SharpIntrinsicAtlas.lean) and [uniform control of the scale](MAKH/TraceWindowHolder.lean), together with [smooth existence](MAKH/CTWRealSolve.lean) and [compactness](MAKH/AscoliSolution.lean).

In the Kähler case, [BoundedLineCover](MAKH/OneChart.lean) requires a suitable chart near each point, a smooth local background potential, upper semicontinuity, local boundedness, line submean inequalities and a measure witness via decreasing smooth approximations. The balance condition is an [integral of top forms](MAKH/KahlerMassBalance.lean). The proof identifies a bounded potential against the strictly positive classical one. It does not prove general uniqueness for two arbitrary bounded potentials with a common singular measure, or construct all the local witnesses from an arbitrary real atlas. The [mean estimate](MAKH/KahlerMeanBounds.lean) is now applied to the same class of local witnesses, including the case of an initially unnormalized potential.

## Checks on this revision

| Check | Result |
|---|---|
| Lean 4.36.0 | `lake build --wfail`, `lake test --wfail` and `lake test` passed. The project has 895 proof modules plus the import root and 444 test modules plus their root. |
| [Supplementary calculations](SectionChecks/README.md) | 64 scalar checks in four independent files passed with warnings treated as errors. They are counted separately from the MAKH declarations and kernel replay below. |
| Statement checks | Both expanded equations and the tests for the prescribed trace, the torus, the radius and the centered Kähler potential passed. |
| Formal dependencies | 11 entry points and 39 required paths checked. |
| Project declarations | 7,680 entries including 3,310 public source, 1,683 private source and 2,687 generated entries. `assert_no_sorry` and `#print axioms` checked 5,301 publicly named constants. |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` occurred. No `sorryAx` or project axioms. |
| Kernel replay | 896 modules including the import root, 7,679 entries replayed and one compiler helper accounted for separately. The per-module counts and before/after hashes agree. Eight selected modules also passed individual LeanChecker replay against their imports. |
| Interface comparison | All 3,282 public source declarations from v6 and all 3,294 from the preceding review have unchanged printed types. This revision adds 16 public source declarations over the preceding review. |
| Vendored Tau Ceti sources | 1,001 modules, 24,011 declarations checked for axiom dependencies, 15,395 public checks. |

The packages are pinned by [lake-manifest.json](lake-manifest.json). The generated [public checks](Tests/Axioms.lean) are supplemented by a [collector](scripts/CollectAxioms.lean) that reads private and generated declarations. [The dependency check](scripts/check_manuscript.py) follows the reported project edges and rejects missing links, including failure to use the three new radius lemmas under either Theorem 1.1 or Theorem 1.2. The resulting `audit/manuscript.json` includes the shortest path found for each required dependency through declarations and their types. The mathematical reading of the corresponding hypotheses is a separate review.

[The kernel driver](scripts/ReplayProject.lean) starts with the external dependencies and replays project modules in dependency order. It checks duplicate theorem types and replays the proofs under fresh names. The sole skipped runtime helper, `MAKH.KahlerMass.primitive._unsafe_rec`, is generated for [primitive](MAKH/KahlerMassTransgression.lean). The mathematical definition and all project theorems are included. External libraries are imported into the initial environment for this replay.

[Verification records](Checks/README.md) include the selected axiom reports and paths for these sources. The four supplementary files use the numbering of the revised paper. Their hypotheses specify the input for each calculation.

## Reproduction

Use Lean 4.36.0, Python 3.10 or newer and GNU sha256sum. From the Lean project directory run

~~~sh
python3 scripts/check_sections.py
lake exe cache get
lake build --wfail
lake build +TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation --wfail
python3 scripts/check_original.py
python3 scripts/check_axioms.py
python3 scripts/check_manuscript.py
lake test --wfail
lake test
python3 scripts/vendor_audit.py
LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true --run scripts/ReplayProject.lean
~~~

The explicit exponential variation target includes the remaining vendor modules.
