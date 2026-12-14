module

import MAKH

open Module Metric MeasureTheory MAKH.Abp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {z : E} {r : ℝ} {u : E → ℝ}

example (hr : 0 < r)
    (hu : ∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x) :
    ∃ y ∈ closedBall z r, (∫ x in closedBall z r, |u x-u y| ∂μ) ≤
      (2*r * 2 ^ finrank ℝ E) * ∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ :=
  local_poincare_explicit μ hr hu

example (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ,
      (∀ x ∈ closedBall z r, ContDiffAt ℝ 1 u x) →
      ∃ c : ℝ, (∫ x in closedBall z r, |u x-c| ∂μ) ≤
        C * ∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ :=
  local_poincare μ hr
