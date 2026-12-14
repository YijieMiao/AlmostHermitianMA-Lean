module

public import MAKH.BTLineSequence

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E]

/-- Bounded upper semicontinuous functions satisfying the usual
submean inequality on complex lines have smooth decreasing psh
approximations on all relatively compact concentric balls. -/
theorem decreasing_of_submean (hJ : ∀ X, J (J X) = -X)
    (hu : UpperSemicontinuousOn u (ball z R))
    (hb : ∃ B : ℝ, ∀ y ∈ ball z R, |u y| ≤ B)
    (hs : LineSubmean J u (ball z R)) (hr : 0 < r) (hrR : r < R) :
    DecreasingPSH J z r u := by
  classical
  borelize E
  obtain ⟨B,hB⟩ := hb
  have h₀ : 0 ≤ B := (abs_nonneg _).trans (hB z (mem_ball_self (hr.trans hrR)))
  let g := fun y => if y ∈ ball z R then u y else B
  have he (y) (hy : y ∈ ball z R) : g y = u y := ite_eq_left hy
  have hg (y) : |g y| ≤ B := by
    by_cases hy : y ∈ ball z R
    · rw [he y hy]; exact hB y hy
    · simp only [g,ite_eq_right hy,abs_of_nonneg h₀,le_refl]
  have hc : UpperSemicontinuous g := by
    intro y
    apply upperSemicontinuousAt_iff.mpr
    intro a ha
    by_cases hy : y ∈ ball z R
    · rw [he y hy] at ha
      have h := upperSemicontinuousWithinAt_iff.mp (hu y hy) a ha
      rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hy)] at h
      filter_upwards [isOpen_ball.mem_nhds hy,h] with w hw hw'
      rwa [he w hw]
    · rw [show g y = B from ite_eq_right hy] at ha
      exact Eventually.of_forall fun w => ((le_abs_self _).trans (hg w)).trans_lt ha
  have hsg : LineSubmean J g (ball z R) := by
    intro x X hmem
    have hx : x ∈ ball z R := by simpa [spin] using hmem 0 (by simp)
    rw [he x hx]
    apply (hs x X hmem).trans_eq
    exact integral_congr_ae (Eventually.of_forall fun a => (he _ (hmem a a.norm_coe.le)).symm)
  obtain ⟨w,hw,ha,ht⟩ := decreasing_of_regularize (J:=J) (z:=z) hc
    (show r < (r+R)/2 by linarith)
    (fun _ hδ => line_regularize hJ hc.measurable hg hsg hrR hδ)
  refine ⟨w,hw,ha,fun y hy => ?_⟩
  rw [← he _ (closedBall_subset_ball hrR hy)]
  exact ht y hy

end MAKH.BT
