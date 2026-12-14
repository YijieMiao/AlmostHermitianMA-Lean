module

public import MAKH.BTLineHessian
public import MAKH.BTLineFubini

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Convolution
set_option maxHeartbeats 820000

private theorem convolution_le {k : E → ℝ}
    (hk : Integrable k volume) (hp : ∀ y, 0 ≤ k y) (h₁ : (∫ y, k y) = 1)
    (hu : Measurable u) {B : ℝ} (hb : ∀ y, |u y| ≤ B)
    (x : E) (c : ℝ) (h : ∀ y, k y ≠ 0 → u (x-y) ≤ c) :
    (∫ y, k y * u (x-y)) ≤ c := by
  have hf : Integrable (fun y => k y * u (x-y)) volume :=
    hk.mul_bdd (hu.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb (x-y)))
  have he : (∫ y, k y * c) = c := by rw [integral_mul_const,h₁,one_mul]
  refine (integral_mono hf (hk.mul_const c) ?_).trans_eq he
  intro y
  by_cases hy : k y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (h y hy) (hp y)

/-- On every relatively compact concentric ball one can regularize from
above using arbitrarily small support, with a fixed larger ball where
the lower bound by the original function still holds. -/
theorem line_regularize (hJ : ∀ X, J (J X) = -X)
    (hu : Measurable u) {B : ℝ} (hb : ∀ y, |u y| ≤ B)
    (hs : LineSubmean J u (ball z R)) (hrR : r < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ SmoothPSH J f (closedBall z r) ∧
      (∀ x ∈ closedBall z ((r+R)/2), u x ≤ f x) ∧
      ∀ x : E, ∀ c : ℝ, (∀ y ∈ ball x δ, u y ≤ c) → f x ≤ c := by
  obtain ⟨k,hk,hc,hp,h₁,hsup,hi⟩ := spin_kernel hJ
    (lt_min hδ (show 0 < (R-r)/2 by linarith))
  have hh : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hc
  have hl : LocallyIntegrable u volume := locallyIntegrable_iff.mpr fun _ h =>
    IntegrableOn.of_bound h.measure_lt_top hu.aestronglyMeasurable B
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hb y))
  let f := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have hf : ContDiff ℝ ∞ f := hc.contDiff_convolution_left _ hk hl
  have H (y) (hy : k y ≠ 0) : ‖y‖ < min δ ((R-r)/2) :=
    (le_add_of_nonneg_right (norm_nonneg (J y))).trans_lt (hsup y hy)
  refine ⟨f,hf,?_,?_,?_⟩
  · intro x hx
    refine ⟨hf.contDiffAt,fun X => hessian_of_submean J (hf.of_le (by simp)) x X ?_⟩
    have ht : ∀ᶠ t : ℝ in 𝓝 0, ‖t • X‖ + ‖J (t • X)‖ < (R-r)/2 :=
      (show Continuous (fun t : ℝ => ‖t • X‖ + ‖J (t • X)‖) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simp only [zero_smul,map_zero,norm_zero]; linarith))
    filter_upwards [ht] with t ht'
    apply convolution_submean J hh hp hu hb
    intro y hy
    apply hs
    intro a ha
    have h₂ := (spin_bound J ha (t • X)).trans_lt ht'
    have h₃ := (lt_min_iff.mp (H y hy)).2
    rw [mem_ball,dist_eq_norm,show x-y+spin J a (t • X)-z =
      (x-z)-y+spin J a (t • X) by abel]
    apply (norm_add_le _ _).trans_lt
    have hx' : ‖x-z‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hx
    linarith only [h₂,h₃,hx',norm_sub_le (x-z) y]
  · intro x hx
    apply convolution_majorizes hJ hh hp h₁ hi hu hb
    intro y hy
    apply hs
    intro a ha
    have h₂ := spin_bound J ha (-y)
    rw [map_neg,norm_neg,norm_neg] at h₂
    have h₃ := (lt_min_iff.mp (hsup y hy)).2
    rw [mem_ball,dist_eq_norm,show x + spin J a (-y)-z = x-z+spin J a (-y) by abel]
    apply (norm_add_le _ _).trans_lt
    have hx' : ‖x-z‖ ≤ (r+R)/2 := by simpa only [mem_closedBall,dist_eq_norm] using hx
    linarith only [h₂,h₃,hx']
  · intro x c hc'
    apply convolution_le hh hp h₁ hu hb
    exact fun y hy => hc' (x-y) (by simpa [mem_ball,dist_eq_norm] using (lt_min_iff.mp (H y hy)).1)

end MAKH.BT
