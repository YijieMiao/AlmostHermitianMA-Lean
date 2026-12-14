module

import MAKH

open MAKH.Profile MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {S : ℝ → E →L[ℝ] E} {a : E} {p L B d e c : ℝ} {h : ℝ → E}

-- The Hilbert–Schmidt inequality is quantitative in every dimension.
example (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖A (b i)‖ ^ 2 :=
  apply_sq_le_hs b A x

-- The upper bound on the entire inverse is part of the result.
example [FiniteDimensional ℝ E] {T : E →L[ℝ] E} (hc : 0 < c) (hg : 2 * ‖T‖ ≤ c) :
    ∃ U : E ≃L[ℝ] E, (∀ x, U x = c • x - T x) ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ 2 / c :=
  velocity_inverse hc hg

-- MA §3.4. The probability law may be any law on the real line.
example [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)
    (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hS : MemLp S 2 μ)
    (hgap : 2 * ‖∫ y, S y ∂μ‖ ≤ p * L * (1+B))
    (hd : ∀ᵐ z ∂μ, ‖deriv h z‖ ≤ d)
    (hODE : ∀ᵐ z ∂μ, (p * L * (1+B)) • deriv h z - S z (deriv h z) = (p*L*B) • a)
    (hvar : √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂μ) (b i)‖ ^ 2 ∂μ) ≤ e) :
    ∃ v : E, (p * L * (1+B)) • v - (∫ y, S y ∂μ) v = (p*L*B) • a ∧
      (∀ᵐ z ∂μ, (p * L * (1+B)) • (deriv h z - v) - (∫ y, S y ∂μ) (deriv h z - v) =
        (S z - ∫ y, S y ∂μ) (deriv h z)) ∧
      (∫ z, ‖deriv h z - v‖ ^ 2 ∂μ) ≤ (2 / (p * L * (1+B)) * d * e) ^ 2 :=
  line_derivative b hp hL hB hS hgap hd hODE hvar

-- In the manuscript, the mean gap follows from the uniform local Hessian bound.
example {C : ℝ} (hop : ∀ᵐ z ∂μ, ‖S z‖ ≤ 3 * C * L)
    (hgap : 2 * (3 * C * L) ≤ p * L * (1+B)) :
    2 * ‖∫ z, S z ∂μ‖ ≤ p * L * (1+B) :=
  mean_gap hop hgap
