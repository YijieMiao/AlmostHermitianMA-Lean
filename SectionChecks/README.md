# Scalar calculations for Sections 3–6

These four files use Lean 4.36.0 alone. Each theorem states the algebraic hypotheses for one calculation. The geometric estimates, regularity and limiting arguments belong to the [main project](../VERIFICATION.md).

| Section | Source | Calculations | Checks | Axioms |
|---|---|---|---:|---|
| 3 | [Two-point comparison](ma_round3_algebra.lean) | Coefficients, drift, completion of the square and reflection | 8 | [Report](../Checks/section3.txt) |
| 4 | [Real Hessian estimate](ma_round4_algebra.lean) | Paired variation, error absorption, polarization and the scale bound | 16 | [Report](../Checks/section4.txt) |
| 5 | [Prescribed trace and sharpness](ma_round5_algebra.lean) | Frozen operator, quadratic iteration, summation and the torus example | 20 | [Report](../Checks/section5.txt) |
| 6 | [Existence and identification](ma_round6_algebra.lean) | Linearization, comparison, passage of bounds to the limit and normalization | 20 | [Report](../Checks/section6.txt) |

## Relation to the paper

* In Section 4, `SectionFour.absorb` bounds the error by applying Young's inequality separately to two terms. The manuscript obtains the bound in (4.17) by completing the square.
* In Section 6, `SectionSix.halfPotential` records the change of normalization used in an earlier draft. From $2p=H$ and $t=n+p$ it derives $2(t-n)=H$. The revised proof applies Chu's estimate to the full potential.
* The earlier v6 numbers in the source comments refer to the [original table](../README.md#earlier-v6-numbering). The [verification report](../VERIFICATION.md) gives the current references.

## Reproduction

From the repository root, run

```sh
python3 scripts/check_sections.py
```

The script runs Lean with warnings treated as errors. It checks the number of theorems in each file and requires one `#print axioms` report per theorem. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To inspect a single file, run e.g. `lean -DwarningAsError=true SectionChecks/ma_round4_algebra.lean`. These checks run independently of `lake test`. No MAKH module imports them.
