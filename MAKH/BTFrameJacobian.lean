module

public import MAKH.BTVariableFrame

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Matrix
variable {I : E →L[ℝ] E} {b : Fin n → E}

/-- The real-linear parametrization furnished by the chosen complex frame. -/
def frameLinear (J : E →L[ℝ] E) (v : Fin n → E) : (Fin n → ℂ) →ₗ[ℝ] E :=
  { toFun := realize J v
    map_add' := by
      intro a b
      simp only [realize,Pi.add_apply,Complex.add_re,Complex.add_im,add_smul,
        Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro c a
      simp only [realize,Pi.smul_apply,Complex.smul_re,Complex.smul_im,
        RingHom.id_apply,smul_add,Finset.smul_sum,smul_assoc] }

/-- Frame volume measured against a single real reference isomorphism.
Ratios of these volumes do not depend on the orientation convention. -/
def frameVolume (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (J : E →L[ℝ] E) (v : Fin n → E) : ℝ :=
  |LinearMap.det (B.toLinearMap ∘ₗ frameLinear J v)|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem SpansComplex.volume_pos (hv : SpansComplex J v) (B : E ≃ₗ[ℝ] (Fin n → ℂ)) :
    0 < frameVolume B J v := by
  let A := B.toLinearMap ∘ₗ frameLinear J v
  have hA : Function.Surjective A := B.surjective.comp hv
  exact abs_pos.mpr (LinearMap.isUnit_det A
    ((LinearMap.isUnit_iff_range_eq_top A).mpr (LinearMap.range_eq_top.mpr hA))).ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem realize_smul (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (a : ℂ) (w : Fin n → ℂ) :
    frameLinear J v (a • w) = a.re • frameLinear J v w + a.im • J (frameLinear J v w) := by
  change realize J v (a • w) = a.re • realize J v w + a.im • J (realize J v w)
  simp only [realize,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    map_add,map_sum,map_smul,hJ,smul_add,Finset.smul_sum,sub_smul,add_smul,
    smul_neg,smul_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem realize_matrix (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    frameLinear J v ∘ₗ P.toLin'.restrictScalars ℝ =
      frameLinear J (fun i => realize J v (fun k => P k i)) := by
  apply LinearMap.ext
  intro a
  have ha : P *ᵥ a = ∑ i, a i • (fun k => P k i) := by
    funext k
    simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  change frameLinear J v (P *ᵥ a) = _
  rw [ha,map_sum]
  simp_rw [realize_smul hJ,Finset.sum_add_distrib]
  rfl

end MAKH.BT
