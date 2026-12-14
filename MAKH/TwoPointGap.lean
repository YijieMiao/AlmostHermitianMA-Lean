module

public import MAKH.TwoPointReflect

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "M" => Matrix ι ι ℂ


variable {A B : Matrix ι ι ℂ} {i : ι} {w K r p q t b l c E : ℝ}

omit [DecidableEq ι] in
theorem val_pos (hA : A.PosDef) (X : V) : 0 ≤ val A X :=
  (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 X.ofLp)).1

/-- A necessary inequality at a positive contact, with no eigenvalue
or condition-number bound on the two Monge–Ampère matrices. -/
theorem gap (hA : A.PosDef) (hB : B.PosDef) (hK : 0 ≤ K)
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 1/3 ≤ p) (hp' : p ≤ 1)
    (hq : p+q-p^2 ≤ 0) (hl : threshold K ≤ l) (hb : 9*(5*K)^2 ≤ b)
    (hw : 0 < w) (hw' : w ≤ 1) (hc : (c-1)*w=l*r^2)
    (ht : 1-t=c⁻¹) (h : Contact i A B K r p q t b l c w)
    (hlog : Real.log A.det.re - Real.log B.det.re +
      (Fintype.card ι + 2 : ℝ) * Real.log c ≤ E) (hE : 0 ≤ E) (hE' : E ≤ 1/2) :
    -4*q ≤ 4*endpointCap K*E + (2*K^2+7*K)*r := by
  have hl' : 0 < l := by unfold threshold at hl; nlinarith
  have hc' : 1 ≤ c := sub_nonneg.mp <| nonneg_of_mul_nonneg_left
    (hc.symm ▸ (show 0 ≤ l*r^2 by positivity) : 0 ≤ (c-1)*w) hw
  have hc'' : 0 < c := lt_of_lt_of_le zero_lt_one hc'
  have ht' : 0 ≤ t := by linarith [inv_le_one_of_one_le₀ hc']
  have ht'' : t < 1 := by linarith [inv_pos.mpr hc'']
  have h₁ := contact_order hK hr ht' ht'' hp hp' hq hl hb hw hc h
  have h₂ := log_gain i hA hB hc'' ht h₁
  dsimp only at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right hlog
    (mul_nonneg hc''.le (val_pos hA _)))
  have h₄ : val B (T i t (radial i)) ≤ val B (radial i) := by
    rw [T_radial,val_scale]
    exact mul_le_of_le_one_left (val_pos hB _) (by nlinarith)
  have h₅ := endpoint hK hr hr' hp hp' hq hw' h _ (radial_norm i)
  have h₆ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₄ (c * val A (radial i)) |>.trans h₃) hw.le
  have h₇ : w*(c*val A (radial i)) ≤ 2*endpointCap K := by
    linarith only [h₅,h₆,mul_le_mul_of_nonneg_right hE'
      (mul_nonneg hw.le (mul_nonneg hc''.le (val_pos hA (radial i))))]
  have h₈ := reflect hK hr hr' ht' ht'' hp' hl' (by nlinarith) hw hc' h
  linarith only [h₆,h₈,mul_le_mul_of_nonneg_left h₇ hE]

end MAKH.TwoPoint
