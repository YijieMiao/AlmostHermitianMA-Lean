module

public import MAKH.QuotientRayleigh

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ
variable {A B : Matrix ι ι ℂ} {i : ι} {w K r p q t b l c E : ℝ}
set_option maxHeartbeats 1800000

/-- Matrix order, reflected pair and determinant identity hold irrespective
of the size of the right hand side modulus. -/
theorem SharpContact.order (hA : A.PosDef) (hB : B.PosDef) (hK : 0 ≤ K)
    (hr : 0 < r) (hp : 1/3 ≤ p) (hp' : p ≤ 1)
    (hq : p+q-p^2 ≤ 0) (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    (hw : 0 < w) (hc : (c-1)*w=l*r^2)
    (ht : 1-t=c⁻¹) (h : SharpContact i A B K r p q t b l c w) :
    let N := star (contraction i t) * B * contraction i t
    let C := c • A
    1 ≤ c ∧ 0 ≤ t ∧ t < 1 ∧ N.PosDef ∧ N ≤ C ∧
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 ∧
    C.det.re / N.det.re = c^(Fintype.card ι + 2) * A.det.re / B.det.re := by
  have hl' : 0 < l := by unfold threshold at hl; nlinarith
  have hc' : 1 ≤ c := sub_nonneg.mp <| nonneg_of_mul_nonneg_left
    (hc.symm ▸ (show 0 ≤ l*r^2 by positivity) : 0 ≤ (c-1)*w) hw
  have hc'' : 0 < c := lt_of_lt_of_le zero_lt_one hc'
  have ht' : 0 ≤ t := by linarith [inv_le_one_of_one_le₀ hc']
  have ht'' : t < 1 := by linarith [inv_pos.mpr hc'']
  have h₁ := contact_order hK hr ht' ht'' hp hp' hq hl hb hw hc h.basic
  let f := WithLp.linearEquiv 2 ℝ (ι → ℂ)
  have hu : IsUnit (contraction i t) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_T,ht]
    exact isUnit_iff_ne_zero.mpr (by simp [hc''.ne'])
  have hn := (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hB
  have ho : star (contraction i t) * B * contraction i t ≤ c • A := by
    refine order_of_unit hn.isHermitian (hA.smul hc'').isHermitian f ?_
    intro X hx
    change val _ X ≤ val _ X
    rw [val_pull,val_smul]
    exact h₁ X hx
  refine ⟨hc',ht',ht'',hn,ho,h.reflect ht' ht'' hp' hl' (by nlinarith) hw hc',?_⟩
  rw [matrix_det_congruence,det_T,ht,Matrix.det_smul_of_tower,Complex.smul_re,
    smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc''),
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,pow_add]
  field_simp

private theorem small_log (hr : 0 < r) (hlog : Real.log r ≤ E) (h : 0 ≤ E) (he : E ≤ 1/2) :
    r ≤ 1+2*E := by
  have h₁ := Real.add_one_le_exp (-Real.log r)
  rw [Real.exp_neg,Real.exp_log hr] at h₁
  have h₂ : 1-E ≤ 1/r := by rw [one_div]; linarith only [hlog,h₁]
  have h₃ := (le_div_iff₀ hr).mp h₂
  apply le_of_mul_le_mul_left _ (show 0 < 1-E by linarith)
  nlinarith only [h,he,h₃]

/-- Quantitative radial gain and exact comparison of complex determinants.
All constants in the lower bound are independent of the spectrum. -/
theorem SharpContact.comparison (hA : A.PosDef) (hB : B.PosDef) (hK : 0 ≤ K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 1/3 ≤ p) (hp' : p ≤ 1)
    (hq : p+q-p^2 ≤ 0) (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    (hw : 0 < w) (hw' : w ≤ 1) (hc : (c-1)*w=l*r^2)
    (ht : 1-t=c⁻¹) (h : SharpContact i A B K r p q t b l c w)
    (hs : (K^2+3*K)*r^2 ≤ -2*q)
    (hlog : Real.log A.det.re - Real.log B.det.re +
      (Fintype.card ι + 2 : ℝ) * Real.log c ≤ E) (hE : 0 ≤ E) (hE' : E ≤ 1/2) :
    let N := star (contraction i t) * B * contraction i t
    let C := c • A
    let R := C.det.re / N.det.re
    N.PosDef ∧ N ≤ C ∧
    2*w*val B (radial i) - c*(2*w*val A (radial i)) ≤ 4*q+(K^2+3*K)*r^2 ∧
    |q| ≤ w*(val C (radial i) - val N (radial i)) ∧
    (∀ Y : V, ‖Y‖ = 1 → w*val B Y ≤ endpointCap K) ∧
    R = c^(Fintype.card ι + 2) * A.det.re / B.det.re ∧
    1+|q|/endpointCap K ≤ R ∧ R ≤ 1+2*E := by
  obtain ⟨hc',ht',ht'',hn,ho,hsharp,he⟩ := h.order hA hB hK hr hp hp' hq hl hb hw hc ht
  have hc'' : 0 < c := lt_of_lt_of_le zero_lt_one hc'
  intro N C R
  have h₄ : val N (radial i) ≤ val B (radial i) := by
    unfold N
    rw [val_pull,T_radial,val_scale]
    exact mul_le_of_le_one_left (val_pos hB _) (by nlinarith)
  have hgap : |q| ≤ w*(val C (radial i)-val N (radial i)) := by
    unfold C
    rw [val_smul,abs_of_nonpos (show q ≤ 0 by nlinarith)]
    linarith only [hs,hsharp,mul_le_mul_of_nonneg_left h₄ hw.le]
  have hcap := endpoint hK hr hr' hp hp' hq hw' h.basic
  have hN := (Complex.pos_iff.mp hn.det_pos).1
  have hC := (Complex.pos_iff.mp (hA.smul hc'').det_pos).1
  have hR : 0 < R := div_pos hC hN
  refine ⟨hn,ho,hsharp,hgap,hcap,he,?_,?_⟩
  · have hle : 1 ≤ R := by
      have h₀ : 0 ≤ Real.log R := matrix_log_det_ratio_nonneg hn ho
      simpa [Real.exp_log hR] using Real.one_le_exp_iff.mpr h₀
    have h₀ := matVal_mono (det_ratio_order hn ho) (radial i).ofLp
    change val C (radial i) ≤ val (R • N) (radial i) at h₀
    rw [val_smul N R] at h₀
    have h₁ : w*val N (radial i) ≤ endpointCap K :=
      (mul_le_mul_of_nonneg_left h₄ hw.le).trans (hcap _ (radial_norm i))
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (show 0 < endpointCap K by
      unfold endpointCap; positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hle),
      mul_le_mul_of_nonneg_left h₀ hw.le,hgap]
  · refine small_log hR ?_ hE hE'
    have hu : IsUnit (contraction i t) := by
      rw [Matrix.isUnit_iff_isUnit_det,det_T,ht]
      exact isUnit_iff_ne_zero.mpr (by simp [hc''.ne'])
    unfold R C N
    rw [Real.log_div hC.ne' hN.ne',matrix_log_det_smul hA hc'',
      matrix_log_det_congruence hB hu,det_T,ht,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc''),Real.log_inv]
    linarith only [hlog]

end MAKH.TwoPoint
