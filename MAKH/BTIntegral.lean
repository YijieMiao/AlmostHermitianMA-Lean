module
public import MAKH.BTDensity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {z : E} {R : ℝ}

/-- Boundary cancellation for a compactly supported flux on a ball.
No differentiability outside the closed ball is used. -/
theorem integral_deriv_zero {g : E → ℂ}
    (hg : ∀ x ∈ closedBall z R, ContDiffAt ℝ 1 g x)
    (hz : ∀ᶠ x in 𝓝ˢ (sphere z R), g x = 0) (X : E) :
    (∫ x in closedBall z R, fderiv ℝ g x X) = 0 := by
  let K := closedBall z R
  let u := K.indicator g
  have hx (x : E) (h : x ∈ K) : u =ᶠ[𝓝 x] g := by
    rcases (mem_closedBall.mp h).eq_or_lt with he|hl
    · have hx : ∀ᶠ y in 𝓝 x, g y = 0 :=
        mem_nhdsSet_iff_forall.mp hz x (mem_sphere.mpr he)
      filter_upwards [hx] with y hy
      by_cases h : y ∈ K <;> simp [u,h,hy]
    · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball.mpr hl)] with y hy
      exact indicator_of_mem hy _
  have hy (x : E) (h : x ∉ K) : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    exact indicator_of_notMem hy _
  have hu : Differentiable ℝ u := by
    intro x
    by_cases h : x ∈ K
    · exact ((hg x h).differentiableAt_one).congr_of_eventuallyEq (hx x h)
    · exact (differentiableAt_const _).congr_of_eventuallyEq (hy x h)
  have he : (fun x => fderiv ℝ u x X) = K.indicator (fun x => fderiv ℝ g x X) := by
    funext x
    by_cases h : x ∈ K
    · simp only [indicator_of_mem h,(hx x h).fderiv_eq]
    · simp only [indicator_of_notMem h,(hy x h).fderiv_eq,fderiv_const_apply,zero_apply]
  have hi : Integrable (fun x => fderiv ℝ u x X) := by
    rw [he,integrable_indicator_iff measurableSet_closedBall]
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact fun x hx => (((hg x hx).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hi' : Integrable u :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((show ContinuousOn g K from fun x h => (hg x h).continuousAt.continuousWithinAt).integrableOn_compact
        (isCompact_closedBall _ _))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=fun _ : E => (1:ℂ)) (g:=u) (v:=X) (μ:=volume)
    (by simp) (by simpa using hi) (by simpa using hi') (fun _ _ => differentiableAt_const _)
      (fun x _ => hu x)
  simp only [one_mul,fderiv_const_apply,zero_apply,zero_mul,integral_zero,neg_zero] at h
  rw [he,integral_indicator measurableSet_closedBall] at h
  exact h

end MAKH.BT
