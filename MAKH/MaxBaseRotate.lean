module

public import MAKH.MaxBaseFinal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F → ℝ}

theorem smooth_unframe (e : V ≃ₗᵢ[ℝ] F) (h : ContDiff ℝ ∞ (f ∘ e)) :
    ContDiff ℝ ∞ f := by
  have hh := h.comp (e.symm.toContinuousLinearEquiv.contDiff)
  simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] using hh

theorem frame_deriv (e : V ≃ₗᵢ[ℝ] F) (h : ContDiff ℝ ∞ f) (v : V) :
    fderiv ℝ (f ∘ e) v = (fderiv ℝ f (e v)).comp (e : V →L[ℝ] F) := by
  exact (((h.differentiable (by simp) _).hasFDerivAt).comp v
    (e : V →L[ℝ] F).hasFDerivAt).fderiv

theorem frame_hess (e : V ≃ₗᵢ[ℝ] F) (h : ContDiff ℝ ∞ f) (v a b : V) :
    Jet.d2 (f ∘ e) v a b = Jet.d2 f (e v) (e a) (e b) := by
  let L := (e : V →L[ℝ] F)
  let P : (F →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ := L.precomp ℝ
  have he : fderiv ℝ (f ∘ e) = P ∘ fderiv ℝ f ∘ L := funext (frame_deriv e h)
  have hd := ((h.fderiv_right (m:=1) (by simp)).differentiable (by simp) (L v)).hasFDerivAt
  have hh := (P.hasFDerivAt.comp v (hd.comp v L.hasFDerivAt)).fderiv
  unfold Jet.d2
  rw [he,hh]
  rfl

theorem frame_bounds (e : V ≃ₗᵢ[ℝ] F) (h : ContDiff ℝ ∞ f) (v : V) :
    ‖fderiv ℝ (f ∘ e) v‖ = ‖fderiv ℝ f (e v)‖ ∧
    ‖Jet.d2 (f ∘ e) v‖ = ‖Jet.d2 f (e v)‖ := by
  refine ⟨by rw [frame_deriv e h,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv],?_⟩
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    rw [frame_hess e h]
    simpa only [LinearIsometryEquiv.norm_map] using
      (Jet.d2 f (e v)).le_opNorm₂ (e a) (e b)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    rw [← frame_hess e h,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact (Jet.d2 (f ∘ e) v).le_opNorm₂ a b

theorem frame_mean (e : V ≃ₗᵢ[ℝ] F) (u : ℝ → V) :
    (∫ t, e (u t) ∂intervalLaw) = e (∫ t, u t ∂intervalLaw) :=
  e.toContinuousLinearEquiv.integral_comp_comm u


section Cost
variable {A D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

theorem frame_coeff (e : A ≃ₗᵢ[ℝ] D) (u : ℝ → A) :
    coeff intervalLaw id (e ∘ u) = e (coeff intervalLaw id u) := by
  unfold coeff
  rw [map_smul,← frame_mean e]
  simp only [Function.comp_apply,map_smul]

theorem frame_cost (e : A ≃ₗᵢ[ℝ] D) (u : ℝ → A) (B : ℝ) :
    cost intervalLaw id B (e ∘ u) = cost intervalLaw id B u := by
  unfold cost
  rw [frame_coeff]
  simp only [Function.comp_apply,← map_smul,← map_sub,LinearIsometryEquiv.norm_map]

theorem frame_feasible (e : A ≃ₗᵢ[ℝ] D) {u : ℝ → A} {ρ : ℝ}
    (hu : AEStronglyMeasurable u intervalLaw)
    (hz : (∫ t, u t ∂intervalLaw) = 0) (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) :
    AEStronglyMeasurable (e ∘ u) intervalLaw ∧ (∫ t, (e ∘ u) t ∂intervalLaw) = 0 ∧
      ∀ᵐ t ∂intervalLaw, ‖(e ∘ u) t‖ ≤ ρ := by
  refine ⟨e.continuous.comp_aestronglyMeasurable hu,?_,?_⟩
  · simp only [Function.comp_apply,frame_mean,hz,map_zero]
  · simpa only [Function.comp_apply,LinearIsometryEquiv.norm_map] using hb

end Cost
end MAKH.Profile
