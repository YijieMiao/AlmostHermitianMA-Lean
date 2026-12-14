module

public import MAKH.PairedChoice

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace MAKH.Orbit
open Profile Paired MAKH.Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {d : E →L[ℝ] E →L[ℝ] E} {ξ : E →L[ℝ] ℝ} {p : ℝ}
  {h : ℝ → E} {U : ℝ → E →L[ℝ] E}
set_option maxHeartbeats 1200000

/-- The V and H fields have zero mean. Unitarity then gives the exact
background contribution; its estimate retains the directional coefficient. -/
theorem fields (ho : ∀ X, ‖J X‖ = ‖X‖)
    (d : E →L[ℝ] E →L[ℝ] E) (ξ : E →L[ℝ] ℝ) (hp : 1 ≤ p)
    (hh : ContinuousOn h Paired.segment) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hu : ContinuousOn U Paired.segment) (hi : ∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖)
    {R : ℝ} (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ R) :
    ContinuousOn (fun z => V J ξ p (h z)) Paired.segment ∧
    (∫ z, V J ξ p (h z) ∂intervalLaw) = 0 ∧
    ContinuousOn (fun z => T J ξ p (h z) (U z)) Paired.segment ∧
    ∀ X : E, ContinuousOn (chosen J d ξ p h X) Paired.segment ∧
      (∫ z, chosen J d ξ p h X z ∂intervalLaw) = 0 ∧
      ((∫ z, ‖T J ξ p (h z) (U z) X‖^2 ∂intervalLaw) - ‖X‖^2 =
        ∫ z, ‖V J ξ p (h z) X‖^2 ∂intervalLaw) ∧
      (∫ z, ‖V J ξ p (h z) X‖^2 ∂intervalLaw) ≤ ((|ξ X| + |ξ (J X)|)*R)^2 := by
  have hv : ContinuousOn (fun z => V J ξ p (h z)) Paired.segment :=
    (V J ξ p).continuous.comp_continuousOn hh
  refine ⟨hv,(variations_mean J d ξ p (law_int hh) hm 0).1,
    hu.clm_comp (continuousOn_const.add hv),?_⟩
  intro X
  refine ⟨((H J d ξ p).flip X).continuous.comp_continuousOn hh,
    (variations_mean J d ξ p (law_int hh) hm X).2,?_⟩
  let f := fun z => V J ξ p (h z) X
  have hc : ContinuousOn f Paired.segment := hv.clm_apply continuousOn_const
  have hf := law_int hc
  have hs : Integrable (fun z => ‖f z‖^2) intervalLaw := law_int (hc.norm.pow 2)
  have h0 : (∫ z, f z ∂intervalLaw) = 0 := by
    change (∫ z, (V J ξ p).flip X (h z) ∂intervalLaw) = 0
    rw [((V J ξ p).flip X).integral_comp_comm (law_int hh),hm,map_zero]
  constructor
  · have he : (∫ z, ‖T J ξ p (h z) (U z) X‖^2 ∂intervalLaw) =
        ∫ z, ‖X‖^2 + 2*⟪X,f z⟫ + ‖f z‖^2 ∂intervalLaw := by
      apply integral_congr_ae
      filter_upwards [ae_segment] with z hz
      change ‖U z (X + f z)‖^2 = _
      rw [hi z hz,norm_add_sq_real]
    have ha : Integrable (fun z => ‖X‖^2 + 2*⟪X,f z⟫) intervalLaw :=
      (integrable_const _).add ((hf.const_inner X).const_mul 2)
    rw [he,integral_add ha hs,
      integral_add (integrable_const _) ((hf.const_inner X).const_mul _),integral_const_mul,
      integral_inner hf,h0,inner_zero_right,integral_const,probReal_univ,one_smul]
    change ‖X‖^2 + 2*0 + (∫ z, ‖f z‖^2 ∂intervalLaw) - ‖X‖^2 = ∫ z, ‖f z‖^2 ∂intervalLaw
    ring
  · have he : (∫ z, ‖f z‖^2 ∂intervalLaw) ≤
        ∫ _z, ((|ξ X| + |ξ (J X)|)*R)^2 ∂intervalLaw := by
      apply integral_mono_ae hs (integrable_const _)
      filter_upwards [ae_segment] with z hz
      exact pow_le_pow_left₀ (norm_nonneg _) ((V_bound ho ξ hp (h z) X).trans
        (mul_le_mul_of_nonneg_left (hb z hz) (by positivity))) 2
    rwa [integral_const,probReal_univ,one_smul] at he

end MAKH.Orbit

