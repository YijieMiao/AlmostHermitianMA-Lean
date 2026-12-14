module

public import MAKH.BTWeak

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

set_option maxHeartbeats 1800000

/-- Local boundedness of the approximating family suffices for both
weighted integrals. We only need measurability on the chosen ball. -/
theorem Approx.weight_integrable (h : Approx J v z R u f)
    (_hr : 0 < r) (hr' : r ≤ R) {g : E → ℝ}
    (hq : ContinuousOn q (closedBall z r)) (hg : ContinuousOn g (closedBall z r)) :
    IntegrableOn (fun y ↦ (max (u y-q y) 0)^2 * g y) (closedBall z r) volume := by
  have hs := closedBall_subset_closedBall (x:=z) hr'
  have hc := isCompact_closedBall z r
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hq
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hg
  have hbd : IntegrableOn (fun _ ↦ (B+A)^2*D) (closedBall z r) volume :=
    integrableOn_const hc.measure_lt_top.ne
  apply Integrable.mono' hbd
  · have hu := h.measurable.mono_measure (Measure.restrict_mono hs le_rfl)
    have hq' := hq.aestronglyMeasurable (μ:=volume) measurableSet_closedBall
    have hp : Continuous (fun a : ℝ ↦ (max a 0)^2) := by fun_prop
    exact (hp.comp_aestronglyMeasurable (hu.sub hq')).mul
      (hg.aestronglyMeasurable measurableSet_closedBall)
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have ha : 0 ≤ A := (norm_nonneg _).trans (hA y hy)
    have hb : 0 ≤ B := (abs_nonneg _).trans (hB y (hs hy))
    have hle : max (u y-q y) 0 ≤ B+A := by
      have hqabs : |q y| ≤ A := by rw [← Real.norm_eq_abs]; exact hA y hy
      exact max_le (by linarith only [abs_le.mp hqabs,abs_le.mp (hB y (hs hy))]) (add_nonneg hb ha)
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (pow_le_pow_left₀ (le_max_right _ _) hle 2) (hD y hy) (norm_nonneg _)
      (sq_nonneg _)

/-- Strict ordering of the densities excludes an interior crossing.
Only positive measure of local superlevel sets at z is required. -/
theorem Approx.no_crossing (h : Approx J v z R u f)
    (hr : 0 < r) (hr' : r < R)
    (hes : ∀ a < u z, ∀ s : ℝ, 0 < s → s < R → 0 < volume (ball z s ∩ {y | a < u y}))
    {g : E → ℝ} (hq : ContinuousOn q (closedBall z r))
    (hf : ContinuousOn f (closedBall z r)) (hg : ContinuousOn g (closedBall z r))
    (hlt : ∀ y ∈ closedBall z r, g y < f y)
    (hi : (∫ y in closedBall z r, (max (u y-q y) 0)^2 * f y) ≤
      ∫ y in closedBall z r, (max (u y-q y) 0)^2 * g y) : u z ≤ q z := by
  by_contra! hcross
  let A := fun y ↦ (max (u y-q y) 0)^2 * f y
  let B := fun y ↦ (max (u y-q y) 0)^2 * g y
  have ha : IntegrableOn A (closedBall z r) volume := h.weight_integrable hr hr'.le hq hf
  have hb : IntegrableOn B (closedBall z r) volume := h.weight_integrable hr hr'.le hq hg
  have hp : 0 ≤ᵐ[volume.restrict (closedBall z r)] (A-B) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hlt y hy).le (sq_nonneg _))
  have hs : 0 < volume (Function.support (A-B) ∩ closedBall z r) := by
    obtain ⟨a,hqa,hau⟩ := exists_between hcross
    have hc := hq.continuousAt (closedBall_mem_nhds z hr)
    obtain ⟨t,ht,hsub⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hqa))
    have hm := lt_min ht hr
    refine (hes a hau _ hm ((min_le_right t r).trans_lt hr')).trans_le (measure_mono ?_)
    rintro y ⟨hy,hy'⟩
    have hdist := mem_ball.mp hy
    have hyd : y ∈ closedBall z r := mem_closedBall.mpr (hdist.le.trans (min_le_right _ _))
    have hyq : q y < u y := (hsub (hdist.trans_le (min_le_left _ _))).trans hy'
    have hpos : 0 < max (u y-q y) 0 := (sub_pos.mpr hyq).trans_le (le_max_left _ _)
    exact ⟨(sub_pos.mpr (mul_lt_mul_of_pos_left (hlt y hyd) (sq_pos_of_pos hpos))).ne',hyd⟩
  have hh := (setIntegral_pos_iff_support_of_nonneg_ae hp (ha.sub hb)).mpr hs
  rw [Pi.sub_def,integral_sub ha hb] at hh
  exact (not_lt.mpr hi) (sub_pos.mp hh)

end MAKH.BT

