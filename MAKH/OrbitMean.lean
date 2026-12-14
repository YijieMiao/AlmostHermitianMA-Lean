module
public import MAKH.PairedDrift

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Real
namespace MAKH.Profile

set_option maxHeartbeats 1000000 in
/-- Split the horizontal error, the linear drift and the variation
of the differential before integration. Only the last term uses the
large local Hessian bound. -/
theorem drift_mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : ℝ → V →L[ℝ] ℝ} {f : V →L[ℝ] ℝ} {W : ℝ → V} {Z : V} {u : ℝ → ℝ}
    {G α β η δ : ℝ} (hG : 0 ≤ G) (hd : 0 ≤ δ)
    (hc : ContinuousOn g Paired.segment) (hW : ContinuousOn W Paired.segment)
    (hu : ContinuousOn u Paired.segment) (hf : ‖f‖ ≤ G)
    (hm : ‖∫ z, W z - Z ∂intervalLaw‖ ≤ α)
    (hβ : ∀ z ∈ Paired.segment, ‖W z - Z‖ ≤ β)
    (hδ : ∀ z ∈ Paired.segment, ‖g z - f‖ ≤ δ)
    (hη : ∀ z ∈ Paired.segment, |g z Z - u z| ≤ η) :
    (∫ z, g z (W z) ∂intervalLaw) ≤ (∫ z, u z ∂intervalLaw) + G*α + δ*β + η := by
  have h₁ : Integrable (fun z => g z (W z)) intervalLaw := Paired.law_int (hc.clm_apply hW)
  have h₂ := Paired.law_int hu
  have h₃ : Integrable (fun z => W z - Z) intervalLaw := Paired.law_int (hW.sub continuousOn_const)
  have h₄ : Integrable (fun z => f (W z - Z)) intervalLaw := f.integrable_comp h₃
  have hb : ∀ᵐ z ∂intervalLaw, ‖g z (W z) - u z - f (W z-Z)‖ ≤ δ*β + η := by
    filter_upwards [Paired.ae_segment] with z hz
    have he : g z (W z) - u z - f (W z-Z) = (g z - f) (W z - Z) + (g z Z - u z) := by
      rw [sub_apply,map_sub,map_sub]
      ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (((g z - f).le_opNorm _).trans
      (mul_le_mul (hδ z hz) (hβ z hz) (norm_nonneg _) hd))
      (by rw [Real.norm_eq_abs];exact hη z hz))
  have he := norm_integral_le_of_norm_le_const hb
  have h₅ : Integrable (fun z => g z (W z) - u z) intervalLaw := h₁.sub h₂
  rw [integral_sub h₅ h₄,integral_sub h₁ h₂,f.integral_comp_comm h₃,probReal_univ,mul_one,
    Real.norm_eq_abs] at he
  have hh := (f.le_opNorm _).trans (mul_le_mul hf hm (norm_nonneg _) hG)
  rw [Real.norm_eq_abs] at hh
  linarith only [(abs_le.mp he).2,(abs_le.mp hh).2]

end MAKH.Profile
