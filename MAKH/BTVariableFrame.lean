module

public import MAKH.BTMeasure

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Matrix
omit [MeasurableSpace E] [BorelSpace E] in
/-- A real-linear choice of complex coordinates, even for a redundant frame. -/
theorem SpansComplex.coordinates (hv : SpansComplex J v) :
    ∃ L : E →L[ℝ] (Fin n → ℂ), ∀ x, realize J v (L x) = x := by
  let A : (Fin n → ℂ) →ₗ[ℝ] E :=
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
  obtain ⟨L,hL⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)
  exact ⟨L.toContinuousLinearMap,fun x => DFunLike.congr_fun hL x⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- A continuously varying family of complex frames multiplies every
density by the same continuous nonnegative real function. -/
theorem SpansComplex.continuous_factor (hv : SpansComplex J v)
    (hJ : ∀ X, J (J X) = -X) {K : Set E} (w : E → Fin n → E)
    (hw : ∀ i, ContinuousOn (fun x => w x i) K) :
    ∃ c : E → ℝ, ContinuousOn c K ∧ (∀ x, 0 ≤ c x) ∧
      ∀ x, ∀ φ : E → ℝ, ∀ y, density J (w x) φ y = c x * density J v φ y := by
  obtain ⟨L,hL⟩ := hv.coordinates
  let P (x : E) := Matrix.of fun i k => L (w x k) i
  have hc : ContinuousOn P K := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_matrix
    intro i k
    exact (continuous_apply i).comp (L.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (hw k)))
  have hd := continuous_id.matrix_det.comp_continuousOn hc
  refine ⟨fun x => (P x).det.re^2 + (P x).det.im^2,
    ((Complex.continuous_re.comp_continuousOn hd).pow 2).add
      ((Complex.continuous_im.comp_continuousOn hd).pow 2),
    fun x => by positivity, ?_⟩
  intro x φ y
  have he : w x = fun i => realize J v (fun k => P x k i) := funext fun i => (hL _).symm
  rw [density,density,he,matrix_change hJ v (P x),det_mul,det_mul,det_conjTranspose]
  simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

end MAKH.BT
