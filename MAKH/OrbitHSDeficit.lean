module
public import MAKH.OrbitDeficit

@[expose] public section
noncomputable section
open Set MeasureTheory Matrix
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Paired

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000

/-- The determinant deficit forces a small *absolute* quadratic gap.
No uniform lower spectral bound is used, and no commutation is needed. -/
theorem absolute_gap {B N : Matrix ι ι ℂ} {s D δ : ℝ} (hB : B.PosDef) (hs : 0 < s)
    (hN : N.PosDef) (hle : N ≤ s • B) (hδ : 0 ≤ δ)
    (hlog : Real.log ((s • B).det.re / N.det.re) ≤ δ)
    {v : ι → ℂ} (hv : 2*matVal B v ≤ D) :
    2*matVal (s • B - N) v ≤ δ*s*D := by
  rw [Real.log_div (Complex.pos_iff.mp (hB.smul hs).det_pos).1.ne'
    (Complex.pos_iff.mp hN.det_pos).1.ne'] at hlog
  have hb : s • B - N ≤ δ • (s • B) :=
    (matrix_gap_le_log_det_gap hN hle).2.trans
      (smul_le_smul_of_nonneg_right hlog (hB.smul hs).posSemidef.nonneg)
  have hmul {t : ℝ} {A : Matrix ι ι ℂ} :
      matVal (t • A) v = t * matVal A v := by
    simp only [matVal,smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]
  have hu := matVal_mono hb v
  rw [hmul,hmul] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hv (mul_nonneg hδ hs.le)]

/-- The mass of the maximizing gain is at most linear in the radius.
This absorbs the L r² error in both the log deficit and the prefactor. -/
theorem gap_scale {C G D Λ l L r σ : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hD : 0 ≤ D) (hl : 0 < l) (hΛ : l ≤ Λ) (hL : 0 ≤ L) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hσ : 0 ≤ σ) (hgain : L*r ≤ 4*G) :
    C*(L*r^2+σ+r) * (1+l*(L*r^2)) * (D*L) ≤
      (C*(4*G+1)*(1+Λ*(4*G))*D)*L*(σ+r) := by
  have ha : 0 < Λ := hl.trans_le hΛ
  have hx : L*r^2 ≤ 4*G*r := by rw [sq,←mul_assoc]; gcongr
  have hy : L*r^2 ≤ 4*G := hx.trans (mul_le_of_le_one_right (by positivity) hr₁)
  have hz : L*r^2+σ+r ≤ (4*G+1)*(σ+r) := by
    linarith only [hx,mul_nonneg hG hσ]
  calc
    _ ≤ C*((4*G+1)*(σ+r)) * (1+Λ*(4*G)) * (D*L) := by gcongr
    _ = _ := by ring

end MAKH.Paired
