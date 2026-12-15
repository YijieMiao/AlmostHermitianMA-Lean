module
public import DiniEndpoint.ABDetLift

/-! Local first and second derivative bounds for the comparison with itself. -/
@[expose] public section
open Filter Topology
open scoped ContDiff
namespace MAKH.AB.Lift

theorem self_local {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, ‖fderiv ℝ f 0‖ ≤ C ∧
      ∀ᶠ z in 𝓝 (0:V), ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ C*‖z‖ ∧ ‖Jet.d2 f z‖ ≤ C := by
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hh : ContinuousAt (Jet.d2 f) 0 :=
    (hg.fderiv_right (m:=∞) (by simp)).continuous.continuousAt
  obtain ⟨K,hK⟩ := (hg.differentiable (by simp) 0).isBigO_sub.bound
  refine ⟨max ‖fderiv ℝ f 0‖ (max K (‖Jet.d2 f 0‖+1)),le_max_left _ _,?_⟩
  have he : ∀ᶠ z in 𝓝 (0:V), ‖Jet.d2 f z‖ < ‖Jet.d2 f 0‖+1 :=
    (continuous_norm.continuousAt.comp (x:=0) (f:=Jet.d2 f) hh).eventually
      (gt_mem_nhds (show ‖Jet.d2 f 0‖ < ‖Jet.d2 f 0‖+1 by linarith))
  filter_upwards [hK,he] with z hz hh'
  refine ⟨?_,le_max_of_le_right (le_max_of_le_right hh'.le)⟩
  simp only [sub_zero] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (norm_nonneg _))

end MAKH.AB.Lift
