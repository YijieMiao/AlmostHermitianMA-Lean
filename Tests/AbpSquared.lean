module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  {J : E → E →L[ℝ] E} {z : E} (η : ContDiffBump z) {u : E → ℝ} (K : ℝ)

example {r : ℝ} (hr : 0 < r) {U : Set E} (ho : IsOpen U)
    (hsub : closedBall z r ⊆ U) (ω : E → Tensor E)
    (hJ : ∀ x ∈ U, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (hω : ContinuousOn ω U) :
    ∃ C : ℝ, ∀ u : E → ℝ, (∀ x ∈ U, ContDiffAt ℝ 2 u x) → (∀ x ∈ U, |u x| ≤ K) →
      (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) →
      (∫ x in closedBall z r, ‖fderiv ℝ u x‖^2 ∂μ) ≤ C :=
  chart_energy_sq μ K hr ho hsub ω hJ hj hω

end MAKH.Abp
end
