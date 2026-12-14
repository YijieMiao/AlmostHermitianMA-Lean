module

public import MAKH.BTFrameJacobian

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frameVolume_matrix (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (P : Matrix (Fin n) (Fin n) ℂ) :
    frameVolume B J (fun i => realize J v (fun k => P k i)) =
      frameVolume B J v * Complex.normSq P.det := by
  rw [frameVolume,← realize_matrix hJ,← LinearMap.comp_assoc,LinearMap.det_comp,abs_mul,
    LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_apply,
    abs_of_nonneg (Complex.normSq_nonneg _)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frameVolume_pull (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (L : E →L[ℝ] E)
    (hL : ∀ X, L (I X) = J (L X)) (b : Fin n → E) :
    frameVolume B J (fun i => L (b i)) = |L.det| * frameVolume B I b := by
  have he : B.toLinearMap ∘ₗ frameLinear J (fun i => L (b i)) =
      (B.toLinearMap ∘ₗ L.toLinearMap ∘ₗ B.symm.toLinearMap) ∘ₗ
        (B.toLinearMap ∘ₗ frameLinear I b) := by
    apply LinearMap.ext
    intro a
    change B (realize J (fun i => L (b i)) a) = B (L (B.symm (B (realize I b a))))
    rw [B.symm_apply_apply]
    simp only [realize,map_add,map_sum,map_smul,hL]
  rw [frameVolume,he,LinearMap.det_comp,LinearMap.det_conj,abs_mul]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The determinant multiplier is precisely the real Jacobian times
the ratio of the two constant frame volumes. -/
theorem SpansComplex.density_jacobian (hv : SpansComplex J v)
    (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (hJ : ∀ X, J (J X) = -X)
    (L : E →L[ℝ] E) (hL : ∀ X, L (I X) = J (L X)) (b : Fin n → E)
    (φ : E → ℝ) (y : E) :
    density J (fun i => L (b i)) φ y =
      (|L.det| * (frameVolume B I b / frameVolume B J v)) * density J v φ y := by
  choose w hw using fun i => hv (L (b i))
  let P := Matrix.of fun i k => w k i
  have he : (fun i => L (b i)) = fun i => realize J v (fun k => P k i) :=
    funext fun i => (hw i).symm
  have hvol := frameVolume_pull B L hL b
  rw [he,frameVolume_matrix B hJ] at hvol
  have hc : |L.det| * (frameVolume B I b / frameVolume B J v) = Complex.normSq P.det := by
    rw [← mul_div_assoc,← hvol,mul_comm]
    exact mul_div_cancel_right₀ _ (hv.volume_pos B).ne'
  rw [he,hc,density,density,matrix_change hJ v P,det_mul,det_mul,det_conjTranspose]
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

end MAKH.BT
