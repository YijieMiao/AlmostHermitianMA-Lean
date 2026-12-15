# Ordinary Dini data and sharpness on a fixed background

[Final statements and proofs](ABTheorems.lean) · [Statement tests](../Tests/DiniEndpoint.lean) · [Verification record](../Checks/DiniEndpoint.txt)

## Theorems

**Theorem A.** For a bounded log density with a Dini modulus, `MAKH.AB.theorem_A` gives a unique normalized classical solution on a compact connected almost Hermitian manifold. It gives uniform bounds for the normalization constant, the potential, its differential, the real Hessian and the complex trace, as well as two-sided bounds relative to the reference form. The coordinate Hessians share a modulus of continuity on every compact subset of a chart. The theorem also identifies normalized viscosity solutions.

The constants precede the quantifier over the data. The scalar and form bounds have separate constants, whose maximum works for both. The proof allows positive complex dimension and a nonnegative size bound. The hypotheses require ordinary Dini integrability of the original modulus, with no trace bound on the solution.

**Theorem B.** In complex dimension at least two, fix a positive size bound and a continuous concave modulus. On each fixed background, `MAKH.AB.theorem_B` proves that the following conditions are equivalent.

1. The modulus satisfies the Dini condition.
2. The smooth solutions have a uniform upper bound on the complex trace.
3. The smooth solutions have a uniform real Hessian bound.
4. Every datum in the class admits a classical solution.

When the integral diverges, [SharpSequence](ABBlowup.lean) gives a single sequence for any prescribed point. The smooth data converge uniformly within the class. The solutions have bounded first derivatives and values, their traces diverge at that point, and their Hessian norms diverge. The limiting datum admits no normalized classical solution. In the equivalences, smoothness of the datum follows from the equation by `smooth_data`.

## Definitions and geometric constructions

[IsDataModulus and DiniAt](../MAKH/Modulus.lean) specify the radius, the modulus and the integral. The exponent in `DiniAt Ω R 1` is one. The [solution predicate](../MAKH/AlmostEquation.lean) includes the normalization, positivity and exterior-power equation. See also [TraceDensity](../MAKH/TwoPointTrace.lean) and [ReferenceBounds](../MAKH/AscoliApprox.lean).

The earlier [comparison reduction](ABManifold.lean) and [sharpness reduction](ABCriterion.lean) remain intermediate results. Both geometric inputs are now proved from the background and data assumptions.

| Part of the proof | Lean sources |
|---|---|
| Regularize the data, solve the auxiliary equations and compare consecutive scales | [Regularization](ABAUXRegularize.lean), [solvability](ABAUXSolve.lean), [chain](ABAUXChain.lean), [continuation](ABAUXEndpoint.lean) |
| Control the moving frame and the largest eigenvalue, including multiplicities | [Uniform gauges](ABGaugeCover.lean), [spectral support](ABLLHessian.lean), [commutation](ABDetHigh.lean), [phase estimate](ABDetPhase.lean), [differential inequality](ABLLDiff.lean) |
| Lift the contact point and estimate the horizontal second variation | [Unitary charts](ABUnitaryPatch.lean), [uniform patches](ABLiftPatch.lean), [mixed derivatives](ABLiftJet.lean), [stationarity](ABAUXStationary.lean), [lifted estimate](ABDetLiftEnd.lean), [horizontal estimate](ABLLHorizontal.lean) |
| Construct the comparison, then pass to general Dini data | [Graph bounds](ABGraphBounds.lean), [comparison](ABAUXGraph.lean), [scaled classes](ABAUXScaled.lean), [classical limit](ABCompletion.lean), [Theorem A](ABTheorems.lean) |
| Localize perturbations at a prescribed point on the fixed manifold | [Profiles](ABLocalProfile.lean), [rescaling](ABRescaleSeries.lean), [scale choices](ABScaleChoice.lean), [cutoffs](ABLocalCutoffs.lean), [first derivatives](ABLocalCOne.lean) |
| Obtain divergence and exclude a classical solution for the limit | [Trace and Hessian](ABSharpTrace.lean), [construction and obstruction](ABBlowup.lean), [Theorem B](ABTheorems.lean) |

In particular, `MAKH.AB.smooth_comparison` proves `SmoothComparison` and `MAKH.AB.build_cutoffs` constructs `Cutoffs`. The comparison for scaled moduli in Theorem A uses the same geometric proof via `Auxiliary.scaled_of_graph`.

## Reproduction

From the repository root, with the pinned dependencies installed, run

```sh
lake build --wfail
lake test --wfail
lake env lean -j2 -DwarningAsError=true scripts/EndpointStatements.lean
python3 scripts/check_endpoint.py
python3 scripts/check_sections.py
```

The [tests](../Tests/DiniEndpoint.lean) apply both theorems directly and check for proof placeholders. The [audit](../scripts/check_endpoint.py) checks module coverage, axiom dependencies and paths from the final statements to the geometric proofs. The [kernel replay](../scripts/ReplayEndpoint.lean) starts with the imported base library and external dependencies and checks all endpoint declarations, including private and generated declarations. Detailed logs go in `audit/`. The 64 separate scalar checks concern the earlier manuscript.

The verification covers the Lean statements and their proofs. The formal arguments can differ from the exposition, for example in the choice of local frames and the continuation argument. The correspondence between the mathematical text and the Lean definitions requires a separate reading.
