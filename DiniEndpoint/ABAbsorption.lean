module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absorption in the differential inequality

The quantities in these lemmas are values at a single point. The Bochner
identity and bounds on derivatives of the moving frame enter as hypotheses.
The positive half of the weighted square must be retained in Young's
inequality before passing from the half-Laplacian to LQ.
-/

@[expose] public section
noncomputable section
namespace MAKH.AB

set_option maxHeartbeats 700000

/-- The drift H(Dᵢ,U) occurs on both sides of the differentiated identity.
It cancels before any absolute value estimate. The remaining error r is
bounded row by row. The term z is the derivative of the smoothed data
plus the contribution from the preceding potential. -/
theorem gradient_square {ι : Type*} [Fintype ι] (a m r : ι → ℝ)
    {P C LQ z e drift third : ℝ} (hP : 0 < P) (ha : ∀ i, 0 ≤ a i)
    (hbochner : LQ / 2 = (∑ i, a i * (m i)^2) + third + drift)
    (hderiv : z = third + drift + ∑ i, a i * r i)
    (herror : ∀ i, r i ≤ C * P + C * √P * m i) (hz : -e ≤ z / P) :
    (∑ i, a i * (m i)^2) / P - (2*C+C^2) * (∑ i, a i) - 2*e ≤ LQ / P := by
  have hr : (∑ i, a i * r i) ≤
      (∑ i, a i * (m i)^2) / 2 + ((2*C+C^2)*P/2) * ∑ i, a i := by
    rw [div_eq_mul_inv (∑ i, a i * (m i)^2),Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq := sq_nonneg (m i - C * √P)
    have ht := Real.sq_sqrt hP.le
    have hi : r i ≤ (m i)^2 / 2 + (2*C+C^2)*P/2 := by
      nlinarith only [herror i,hsq,congrArg (fun y => C^2*y) ht]
    linarith only [mul_le_mul_of_nonneg_left hi (ha i)]
  rw [le_div_iff₀ hP] at hz
  rw [le_div_iff₀ hP,sub_mul,sub_mul,div_mul_cancel₀ _ hP.ne']
  linarith only [hr,hbochner,hderiv,hz]

/-- The reciprocal weight used in the variable penalty. The term S/P
drops out by the smallness choice for κ, even away from the contact. -/
theorem reciprocal_weight {k A h n G F S B e LQ Lh Lφ T : ℝ}
    (hk : 0 ≤ k) (hS : 0 ≤ S) (hsmall : B*k^2 ≤ k)
    (hsq : S - B*F - e ≤ LQ) (hexp : Lh = A*h*(F-n) + A^2*h*G)
    (hadd : Lφ = k*LQ + Lh) (hgrad : 2*T ≤ B*k^2*S + 4*A^2*h^2*G) :
    -Lφ + 2*T ≤ k*(B*F + e) + A*h*(n-F) + (4*h-1)*A^2*h*G := by
  linarith only [mul_le_mul_of_nonneg_left hsq hk,
    mul_le_mul_of_nonneg_right hsmall hS,hexp,hadd,hgrad]

/-- Absorb all remaining terms of the logarithmic inequality, including
the unweighted error A² h² P/λ. Here S denotes the ratio S/P and
the hypotheses on its coefficient and the last error are separate. -/
theorem absorb_log {k A h C ε F G S T err z L : ℝ}
    (hk : 0 ≤ k) (hA : 1 ≤ A) (hh : 1 ≤ h)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hk' : C*k^2 ≤ k/4) (hε : C*ε ≤ 1/2) (ha : C/ε + C*k ≤ A/2)
    (he : err ≤ k*S/2)
    (hl : -C*T + (A*h-C*h/ε-C*k)*F + (1-C*ε)*A^2*h*G +
      (k-C*k^2)*S - err + z ≤ L) :
    -C*T + F/2 + G/2 + k*S/4 + z ≤ L := by
  have h1 : 1/2 ≤ A*h-C*h/ε-C*k := by
    rw [mul_div_right_comm]
    have ht : 0 ≤ C*k := mul_nonneg hC hk
    nlinarith only [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ h),
      mul_le_mul_of_nonneg_left hh ht,one_le_mul_of_one_le_of_one_le hA hh]
  have h2 : 1/2 ≤ (1-C*ε)*A^2*h := by
    have hx := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA (n:=2)) hh
    rw [mul_assoc]
    exact le_trans (by linarith only [hε] : 1/2 ≤ 1-C*ε)
      (le_mul_of_one_le_right (by linarith only [hε]) hx)
  linarith only [hl,he,mul_le_mul_of_nonneg_right h1 hF,
    mul_le_mul_of_nonneg_right h2 hG,mul_le_mul_of_nonneg_right hk' hS]

/-- The power eliminates the adverse log-gradient term at an arbitrary
point of contact. The previous-step term is kept with its sign. -/
theorem power_absorption {Y p C T L H R LY : ℝ} (hY : 0 ≤ Y)
    (hp : 0 ≤ p) (hlarge : C ≤ p) (hT : 0 ≤ T)
    (hl : -C*T + H + R ≤ L) (hchain : LY = p*Y*L + p^2*Y*T) :
    p*Y*H + p*Y*R ≤ LY := by
  linarith only [hchain,mul_le_mul_of_nonneg_left hl (mul_nonneg hp hY),
    mul_le_mul_of_nonneg_right hlarge (show 0 ≤ p*Y*T by positivity)]

end MAKH.AB
