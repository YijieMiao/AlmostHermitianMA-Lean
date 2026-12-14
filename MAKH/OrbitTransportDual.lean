module

public import MAKH.OrbitTransportFields

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace MAKH.Orbit
open Profile
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1100000

theorem norm_by_unit {X : E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ Z : E, ‖Z‖ = 1 → ‖⟪Z,X⟫‖ ≤ r) : ‖X‖ ≤ r := by
  by_cases hx : X = 0
  · rwa [hx,norm_zero]
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖X‖⁻¹ • X) (by simp [norm_smul,hx])
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ‖X‖⁻¹ * ‖X‖^2 = ‖X‖ by field_simp,Real.norm_of_nonneg hn.le] at hh
  exact hh

theorem dual_cancellation [FiniteDimensional ℝ E] {g h : ℝ → E} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hg : ContinuousOn g Paired.segment)
    (hh : ContinuousOn h Paired.segment) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hb : ∀ Z : E, ‖Z‖ = 1 → ∃ L : E →L[ℝ] ℝ, ∀ z ∈ Paired.segment,
      ‖⟪Z,g z⟫‖ ≤ s ∧ ‖⟪Z,g z⟫ - L (h z)‖ ≤ t) :
    (∀ z ∈ Paired.segment, ‖g z‖ ≤ s) ∧ ‖∫ z, g z ∂intervalLaw‖ ≤ t := by
  constructor
  · intro z hz
    apply norm_by_unit hs
    intro Z hZ
    obtain ⟨_,h⟩ := hb Z hZ
    exact (h z hz).1
  apply norm_by_unit ht
  intro Z hZ
  obtain ⟨L,hL⟩ := hb Z hZ
  have hb' : ∀ᵐ z ∂intervalLaw, ‖⟪Z,g z⟫ - L (h z)‖ ≤ t :=
    Paired.ae_segment.mono fun z hz => (hL z hz).2
  have he := norm_integral_le_of_norm_le_const hb'
  have hl : Integrable (fun z => L (h z)) intervalLaw :=
    Paired.law_int (L.continuous.comp_continuousOn hh)
  rw [integral_sub ((Paired.law_int hg).const_inner Z) hl,integral_inner (Paired.law_int hg),
    L.integral_comp_comm (Paired.law_int hh),hm,map_zero,sub_zero,probReal_univ,mul_one] at he
  exact he

end MAKH.Orbit

