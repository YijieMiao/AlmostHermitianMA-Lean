module

public import MAKH.CTWKernel

@[expose] public section
noncomputable section
open Module Filter Topology
open scoped ContDiff
namespace MAKH.CTW
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate transport under any invertible real linear chart map,
including nonisometric maps. -/
theorem jet_transport (L : E ≃L[ℝ] F) {u : E → ℝ} {x : F}
    (hu : ContDiffAt ℝ 2 u (L.symm x)) :
    (∀ X, fderiv ℝ (u ∘ L.symm) x (L X) = fderiv ℝ u (L.symm x) X) ∧
    (∀ X Y, fderiv ℝ (fderiv ℝ (u ∘ L.symm)) x (L X) (L Y) =
      fderiv ℝ (fderiv ℝ u) (L.symm x) X Y) := by
  let C := (ContinuousLinearMap.compL ℝ F E ℝ).flip L.symm.toContinuousLinearMap
  have h : fderiv ℝ (u ∘ L.symm) =ᶠ[𝓝 x] C ∘ ((fderiv ℝ u) ∘ L.symm) := by
    filter_upwards [L.symm.continuous.continuousAt.eventually
      (hu.eventually (by simp))] with y hy
    rw [fderiv_comp _ (hy.differentiableAt (by norm_num)) L.symm.differentiableAt,
      L.symm.fderiv]
    rfl
  constructor
  · intro X
    rw [h.self_of_nhds]
    change fderiv ℝ u (L.symm x) (L.symm (L X)) = _
    rw [L.symm_apply_apply]
  intro X Y
  have h' : DifferentiableAt ℝ (fderiv ℝ u) (L.symm x) :=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [h.fderiv_eq, fderiv_comp _ C.differentiableAt (h'.comp _ L.symm.differentiableAt),
    C.fderiv, fderiv_comp _ h' L.symm.differentiableAt, L.symm.fderiv]
  change fderiv ℝ (fderiv ℝ u) (L.symm x) (L.symm (L X)) (L.symm (L Y)) = _
  rw [L.symm_apply_apply,L.symm_apply_apply]

end MAKH.CTW
