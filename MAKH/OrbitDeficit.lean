module
public import MAKH.OrbitMatrix

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Paired
open Profile

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1200000 in
/-- Transfer from the twice-evaluated real quadratic forms to the relative
log determinant estimate on the original parameter interval. The input
D only measures the upper scale of the central form. -/
theorem deficit_of_quadratics {A : Matrix ι ι ℂ} {Y V : ℝ → Matrix ι ι ℂ}
    {s R ω D : ℝ} (f : E ≃ₗ[ℝ] (ι → ℂ)) (hA : A.PosDef) (hs : 0 < s)
    (hY : ∀ z ∈ segment, (Y z).PosDef)
    (cY : ContinuousOn Y segment) (cV : ContinuousOn V segment)
    (hmean : (∫ z, V z ∂intervalLaw) = 0)
    (hV : ∀ z ∈ segment, ‖V z‖ ≤ R) (hR : R ≤ 1/2)
    (hmod : ∀ z ∈ segment, Real.log A.det.re - Real.log (Y z).det.re ≤ ω)
    (hD : ∀ X, ‖X‖ = 1 → 2 * matVal A (f X) ≤ D)
    {central Q : E → ℝ} {endpt : ℝ → E → ℝ}
    (hcent : ∀ X, 2 * matVal A (f X) = central X)
    (hend : ∀ z ∈ segment, ∀ X, 2 * matVal (star (1+V z) * Y z * (1+V z)) (f X) = endpt z X)
    (hcmp : ∀ X, ‖X‖ = 1 → 0 ≤ Q X ∧
      Q X ≤ s * central X - ∫ z, endpt z X ∂intervalLaw) :
    let P := fun z => star (1+V z) * Y z * (1+V z)
    let N := ∫ z, P z ∂intervalLaw
    let δ := Fintype.card ι * (s-1) + ω + 8*Fintype.card ι*R^2
    N.PosDef ∧ N ≤ s • A ∧
    0 ≤ Real.log (s • A).det.re - Real.log N.det.re ∧
    Real.log (s • A).det.re - Real.log N.det.re ≤ δ ∧
    ∀ X, ‖X‖ = 1 → Q X ≤ δ * s * D := by
  intro P N δ
  have cT : ContinuousOn (fun z => 1+V z) segment := continuousOn_const.add cV
  have cP : ContinuousOn P segment := (cT.star.mul cY).mul cT
  obtain ⟨hN,hlog⟩ := interval_deficit hA hs hY cY cV hmean hV hR hmod
  have hmul {t : ℝ} {B : Matrix ι ι ℂ} (v : ι → ℂ) :
      matVal (t • B) v = t * matVal B v := by
    simp only [matVal,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  have hreal (X : E) (hx : ‖X‖ = 1) :
      Q X ≤ 2*(matVal (s • A) (f X) - matVal N (f X)) := by
    have he : (∫ z, endpt z X ∂intervalLaw) = 2 * matVal N (f X) := by
      rw [matVal_mean cP,← integral_const_mul]
      exact integral_congr_ae (ae_segment.mono fun z hz => (hend z hz X).symm)
    rw [hmul]
    linarith only [(hcmp X hx).2,he,congrArg (s * ·) (hcent X)]
  have hle : N ≤ s • A := by
    apply order_of_unit hN.isHermitian (hA.smul hs).isHermitian f
    intro X hx
    linarith only [(hcmp X hx).1,hreal X hx]
  obtain ⟨_,hgap⟩ := matrix_gap_le_log_det_gap hN hle
  have h0 := matrix_log_det_ratio_nonneg hN hle
  rw [Real.log_div (Complex.pos_iff.mp (hA.smul hs).det_pos).1.ne'
    (Complex.pos_iff.mp hN.det_pos).1.ne'] at h0
  have hd : 0 ≤ δ := h0.trans hlog
  have hop : N ≤ s • A := hle
  have hbound : s • A - N ≤ δ • (s • A) :=
    hgap.trans (smul_le_smul_of_nonneg_right hlog (hA.smul hs).posSemidef.nonneg)
  refine ⟨hN,hop,h0,hlog,?_⟩
  intro X hx
  have hv := matVal_mono hbound (f X)
  rw [hmul,hmul] at hv
  have hsub : matVal (s • A - N) (f X) =
      matVal (s • A) (f X) - matVal N (f X) := by
    simp only [matVal,sub_mulVec,dotProduct_sub,Complex.sub_re]
  rw [hsub,hmul] at hv
  apply (hreal X hx).trans
  rw [hmul]
  linarith only [hv,mul_le_mul_of_nonneg_left (hD X hx) (mul_nonneg hd hs.le)]

end MAKH.Paired
