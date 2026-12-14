module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

/-! Positive normalized smooth convolution in a real coordinate space, MA §4.2. -/

noncomputable section

open Function MeasureTheory Measure ContinuousLinearMap Metric
open scoped Convolution ContDiff

namespace MAKH.Mollify

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem average_difference [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E))
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    {b : ℝ} (hb : ∀ z, ‖z‖ < φ.rOut → |f z - g z| ≤ b) :
    |(∫ z, φ.normed μ z * f z ∂μ) - (∫ z, φ.normed μ z * g z ∂μ)| ≤ b := by
  have hi (q : E → ℝ) (hq : Continuous q) :
      Integrable (fun z => φ.normed μ z * q z) μ :=
    (φ.continuous_normed.mul hq).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right (f' := q))
  rw [← integral_sub (hi f hf) (hi g hg), ← Real.norm_eq_abs]
  have hp : Integrable (φ.normed μ) μ :=
    φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  refine (norm_integral_le_of_norm_le (hp.mul_const b) ?_).trans_eq ?_
  · filter_upwards with z
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed z)]
    by_cases hz : φ.normed μ z = 0
    · simp [hz]
    have hz' : z ∈ support (φ.normed μ) := hz
    rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hz'
    exact mul_le_mul_of_nonneg_left (hb z hz') (φ.nonneg_normed z)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The same compactly supported normalized kernel works for all points
and all comparisons. Only values strictly inside the specified radius enter. -/
theorem smooth_average {f : E → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x a b, (∀ z, ‖z‖ < δ → |f (x-z) - a| ≤ b) → |g x - a| ≤ b) ∧
      (∀ x y b, (∀ z, ‖z‖ < δ → |f (x-z) - f (y-z)| ≤ b) → |g x - g y| ≤ b) := by
  borelize E
  let μ : Measure E := addHaar
  let φ : ContDiffBump (0 : E) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have he (x : E) : g x = ∫ z, φ.normed μ z * f (x-z) ∂μ := rfl
  have hc (x : E) : Continuous (fun z => f (x-z)) := hf.comp (continuous_const.sub continuous_id)
  refine ⟨g, φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.locallyIntegrable, ?_, ?_⟩
  · intro x a b hab
    have h := average_difference (μ := μ) φ (hc x) (continuous_const (y := a)) hab
    rw [integral_mul_const, φ.integral_normed, one_mul] at h
    rw [he]
    exact h
  · intro x y b hb
    rw [he, he]
    exact average_difference φ (hc x) (hc y) hb

end MAKH.Mollify
