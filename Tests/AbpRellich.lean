module

import MAKH

noncomputable section
namespace MAKH.Abp

open Filter Topology MeasureTheory Set Metric
open scoped ENNReal ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

example {z : E} {r : ℝ} (hr : 0 < r)
    {U : Set E} (ho : IsOpen U) (hsub : closedBall z r ⊆ U)
    (u : ℕ → E → ℝ) (hu : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (u i) x)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ i x, |u i x| ≤ K)
    (hd : ∀ R : ℝ, r < R → closedBall z R ⊆ U → ∃ C : ℝ,
      ∀ i, (∫ x in closedBall z R, ‖fderiv ℝ (u i) x‖ ∂μ) ≤ C) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x in closedBall z r, |u (τ i) x - u (τ j) x| ∂μ) < ε :=
  rellich_on_chart μ hr ho hsub u hu hK hk hd

end MAKH.Abp
end
