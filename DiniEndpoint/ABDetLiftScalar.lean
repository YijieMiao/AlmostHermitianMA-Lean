module
public import DiniEndpoint.ABDetPhase

/-! Uniform constant in the reciprocal-weight estimate. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096


namespace DiagonalGauge

def penaltyConstant (n : ℕ) (R C A U : ℝ) : ℝ :=
  (U+1) * (speedConstant C + 2 + A*U*n + 4*A^2*U^2 + 7*R^2)

theorem penaltyConstant_nonneg {n : ℕ} {R C A U : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hU : 0 ≤ U) : 0 ≤ penaltyConstant n R C A U := by
  unfold penaltyConstant speedConstant
  positivity

theorem penalty_scalar {n : ℕ} {R C A U P κ M G S h c d e l q : ℝ}
    (hC : 0 ≤ C) (hP : 0 < P) (hk : 0 ≤ κ) (hk' : κ ≤ 1/64) (hA : 1 ≤ A)
    (hS : 0 ≤ S) (hM : 0 ≤ M) (hG : 0 ≤ G) (he : 0 ≤ e)
    (hc : 0 ≤ c) (hc' : c ≤ U) (hh : 0 ≤ h) (hh' : h ≤ U) (hd : d ≤ 1)
    (hl : κ*(S/P-speedConstant C*M-2*e) + A*h*(M-n) + A^2*h*G ≤ l)
    (hq : 2*q ≤ 64*κ^2*S/P + 4*A^2*h^2*G) :
    c*(-l+q) + c*q + 7*(c+d)*R^2*M ≤ penaltyConstant n R C A U * (1 + M + G + e) := by
  have hU := hc.trans hc'
  have ha := zero_le_one.trans hA
  have hb : 0 ≤ speedConstant C := by unfold speedConstant; positivity
  have hs : 64*κ^2*S/P ≤ κ*(S/P) := by
    rw [← mul_div_assoc]
    gcongr
    linarith only [mul_le_mul_of_nonneg_right hk' hk]
  have h₁ : -l + 2*q ≤ speedConstant C*M + 2*e + A*U*n + 4*A^2*U^2*G := by
    have hu : κ ≤ 1 := hk'.trans (by norm_num)
    have h₀ := mul_le_mul_of_nonneg_right hu (show 0 ≤ speedConstant C*M+2*e by positivity)
    have hh₁ : A*h*n ≤ A*U*n := by gcongr
    have hh₂ : 4*A^2*h^2*G ≤ 4*A^2*U^2*G := by gcongr
    linarith only [hl,hq,hs,h₀,hh₁,hh₂,show 0 ≤ A*h*M by positivity,show 0 ≤ A^2*h*G by positivity]
  let D := 1 + M + G + e
  have h₂ : speedConstant C*M + 2*e + A*U*n + 4*A^2*U^2*G ≤
      (speedConstant C + 2 + A*U*n + 4*A^2*U^2)*D := by
    have hu : 1 ≤ D := by unfold D; linarith
    rw [add_mul,add_mul,add_mul]
    apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by unfold D; linarith) hb
        · exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (by norm_num)
      exact le_mul_of_one_le_right (by positivity) hu
    exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (by positivity)
  have h₃ : c*(-l+2*q) ≤ (U+1)*((speedConstant C + 2 + A*U*n + 4*A^2*U^2)*D) :=
    (mul_le_mul_of_nonneg_left (h₁.trans h₂) hc).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by unfold D; positivity))
  have h₄ : 7*(c+d)*R^2*M ≤ 7*(U+1)*R^2*D := by
    apply le_trans (b:=7*(U+1)*R^2*M)
    · gcongr
    exact mul_le_mul_of_nonneg_left (by unfold D; linarith) (by positivity)
  unfold D at h₃ h₄
  unfold penaltyConstant
  linarith only [h₃,h₄]

end DiagonalGauge
end MAKH.AB
