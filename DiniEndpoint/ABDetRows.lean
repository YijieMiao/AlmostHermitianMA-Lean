module
public import DiniEndpoint.ABDetExpansion

/-! Third derivative rows. The transverse contribution agrees with
the gain of the Rayleigh lower support. -/

@[expose] public section
noncomputable section
open Matrix Module
open scoped RealInnerProductSpace ComplexConjugate
namespace MAKH.AB
open MAKH.Intrinsic Largest
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] E}

local notation "Tri" => E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
def thirdRow (T : Tri) (X Y V : E) : E →L[ℝ] ℂ :=
  (Real.sqrt 2)⁻¹ • ((Complex.ofRealCLM.comp (T X V)) +
    Complex.I • Complex.ofRealCLM.comp (T Y V))

theorem thirdRow_norm (T : Tri) (X Y V W : E) :
    ‖thirdRow T X Y V W‖^2 = ((T X V W)^2 + (T Y V W)^2)/2 := by
  simp only [thirdRow,_root_.smul_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem thirdRow_mixed (T : Tri) (X Y V : E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (i : Fin n) :
    2 * (mixedRow b (thirdRow T X Y V) i).re =
      T X V (b (.inl i)) + T Y V (b (.inr i)) ∧
    2 * (mixedRow b (thirdRow T X Y V) i).im =
      T Y V (b (.inl i)) - T X V (b (.inr i)) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, ← pow_two,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  have h₁ (W : E) : (Real.sqrt 2 : ℂ) * (thirdRow T X Y V W) =
      (T X V W : ℂ) + Complex.I * (T Y V W : ℂ) := by
    simp only [thirdRow,_root_.smul_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
  have he : (2:ℂ) * mixedRow b (thirdRow T X Y V) i =
      (T X V (b (.inl i)) : ℂ) + Complex.I * (T Y V (b (.inl i)) : ℂ) -
      Complex.I * ((T X V (b (.inr i)) : ℂ) + Complex.I * (T Y V (b (.inr i)) : ℂ)) := by
    rw [← hs,mixedRow,mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
      mul_sub,h₁,mul_left_comm _ Complex.I,h₁]
  constructor
  · simpa using congrArg Complex.re he
  · simpa using congrArg Complex.im he

namespace Largest.Spectrum
variable (s : Spectrum S ι)
def d (T : Tri) (X Y : E) (i : s.Other) :=
  thirdRow T X Y (s.e s.k) (s.e i)
def xi (T : Tri) (X Y : E) := thirdRow T X Y (s.e s.k) (s.e s.k)

theorem gain_row (T : Tri) (X Y : E) :
    U (s.l s.k) s.transverse (s.d T X Y) = (s.gain T X + s.gain T Y) / s.l s.k := by
  simp only [U,d,transverse,thirdRow_norm]
  rw [s.sum_other (fun i => 2 * (((T X (s.e s.k) (s.e i))^2 +
    (T Y (s.e s.k) (s.e i))^2)/2) / (s.l s.k * (s.l s.k-s.l i+1)))]
  unfold gain
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_eq_div_div_swap]
  ring

theorem row_exact (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (T : Tri) (X Y : E) :
    s.xi T X Y = rowTerm (s.zeta J) (nu b (s.e s.k)) (s.d T X Y)
      (mixedRow b (thirdRow T X Y (s.e s.k))) := by
  unfold rowTerm d xi
  rw [s.zeta_lin hj ho,mixedRow_eval b hj hb]
  ring

theorem row_error (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖)
    (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (T : Tri) (X Y : E)
    (B : Fin n → ℂ) {m : ℝ}
    (he : ∀ i, ‖mixedRow b (thirdRow T X Y (s.e s.k)) i - B i‖ ≤ m) :
    ‖s.xi T X Y - rowTerm (s.zeta J) (nu b (s.e s.k)) (s.d T X Y) B‖ ≤ (2*n : ℝ) * m := by
  rw [s.row_exact hj ho b hb]
  unfold rowTerm
  rw [add_sub_add_left_eq_sub,← mul_sub,← Finset.sum_sub_distrib,norm_mul]
  have hν := nu_norm b (s.e s.k)
  rw [s.e.orthonormal.1,one_pow] at hν
  have h (i : Fin n) : ‖nu b (s.e s.k) i‖ ≤ 1 := by
    have h' := Finset.single_le_sum (fun j _ => sq_nonneg ‖nu b (s.e s.k) j‖) (Finset.mem_univ i)
    nlinarith only [h',hν]
  have hr : ‖(Real.sqrt 2 : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_assoc]
  apply mul_le_mul hr _ (norm_nonneg _) (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  rw [show (n:ℝ) * m = ∑ _ : Fin n, m by simp]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,norm_mul,Complex.norm_conj]
  exact (mul_le_mul (h i) (he i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Largest.Spectrum
end MAKH.AB
