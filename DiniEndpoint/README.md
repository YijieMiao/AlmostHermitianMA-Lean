# Ordinary Dini data and sharpness on a fixed background

**Status on 15 December 2026.** The two endpoint theorems are conditional reductions. The geometric hypotheses are visible in their Lean types. The baseline estimates at [fef60f4](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/fef60f4d66446c7a1f0b641daa517d9f25615267) remain available with their original hypotheses and numbering.

## Entry points

* [Theorem A](ABManifold.lean) is `MAKH.AB.theorem_A_of_comparison`. It requires `SmoothComparison` on the classes used for smoothing. Given this input, the conclusion covers ordinary Dini data, classical existence, uniqueness, identification with viscosity solutions, bounds for the two forms, the intrinsic Hessian, the trace and a common modulus on compact chart sets. It assumes no trace bound on the given solution.
* [Theorem B](ABCriterion.lean) is `MAKH.AB.theorem_B_of_comparison_and_cutoffs`. It requires the smooth comparison on the original and scaled classes in the Dini case and a realization of `Cutoffs` at a prescribed point in the non-Dini case. For a continuous concave modulus the result is the equivalence of the Dini integral, a uniform complex trace bound, a uniform real Hessian bound and classical solvability throughout the class. The dimension assumption is $n\ge2$ and the data bound is positive.

## Proofs and their scope

| Argument | Lean source | What is checked |
|---|---|---|
| Auxiliary scales | [ABDyadic](ABDyadic.lean), [ABScaleFacts](ABScaleFacts.lean) | Log-density oscillation, change of variables, uniform dyadic summation, the interpolation limit, and the maximum principle recurrence from the operator ordering at extrema. |
| Differential inequality | [ABWeights](ABWeights.lean), [ABAbsorption](ABAbsorption.lean) | Second derivative of the log determinant, Hermitian row decomposition, weighted Cauchy–Schwarz, Young's inequality with half of the positive square retained, and absorption under the stated pointwise bounds. |
| Endpoint maxima | [ABFirst](ABFirst.lean), [ABLast](ABLast.lean) | The first loss tends to zero by the mean value theorem on one geodesic under the first-jet hypotheses. The last maximum equals $1/4$ under the successive upper bounds and the strict final decrement. |
| Contact comparison | [ABComparison](ABComparison.lean), [ABIteration](ABIteration.lean) | One-sided bound, choice of parameters, real frame estimate, testing the bilinear form on the difference of two directions, contraction and telescoping. |
| Classical limit | [ABCompletion](ABCompletion.lean), [ABManifold](ABManifold.lean) | Smooth estimates imply compactness, classical solvability and the chart modulus at Dini exponent one. The manifold reduction uses the earlier Dini gradient estimate to bound the scale. The independent interpolation argument is in ABScaleFacts. |
| Necessity | [ABSharp](ABSharp.lean), [ABSharpScales](ABSharpScales.lean), [ABSharpSeries](ABSharpSeries.lean), [ABSharpTrace](ABSharpTrace.lean) | Non-Dini divergence, a diagonal determinant identity, summation of the disjoint and overlapping increments, convergence, obstruction to any normalized classical solution, and divergence of the intrinsic trace and Hessian from a center lower bound. |
| General upper moduli | [ABEffective](ABEffective.lean) | Effective modulus, concavity reduction and subdivision on a compact Riemannian manifold. |

The rows describe individual results. Some are independent checks and do not occur in the proof terms of the two entry points. In particular a conditional comparison theorem cannot construct the data required by its own hypotheses.

### Remaining geometric arguments

1. **SmoothComparison.** Starting with an actual smooth solution, construct the regularized auxiliary solutions by continuation. Establish the moving-frame identities and their error estimates, produce the tangent-bundle maximum and its lifted estimates, and instantiate the first-step and refinement hypotheses with these solutions. The library proves the consequences of the contact inequalities. The existence of comparison data for every large solution remains open in this formalization.
2. **Cutoffs.** Construct the smooth potentials and log densities on each background. Verify positivity after rescaling, the center and axis identities, support and oscillation bounds, and the common first-derivative bound for the sequence. The criterion uses local hypotheses for the potentials, the annular terms and the remainders. The original flat-torus result with a trace cap is a separate theorem.

### Reproduction

From the repository root with its pinned dependencies, run

```sh
lake build --wfail
lake test --wfail
python3 scripts/check_endpoint.py
python3 scripts/check_sections.py
```

The [audit driver](../scripts/check_endpoint.py) checks module coverage and axiom dependencies of all the new declarations, including private and generated ones. It then [replays](../scripts/ReplayEndpoint.lean) the compiled endpoint modules in the Lean kernel against their imported dependencies. The generated logs go in `audit/`. A [short record](../Checks/DiniEndpoint.txt) is included here. The main build includes DiniEndpoint. The pre-existing test driver and 64 standalone calculations check the earlier results.

A successful run verifies the Lean declarations with their displayed hypotheses. It does not establish either geometric realization or certify every step of the accompanying paper.
