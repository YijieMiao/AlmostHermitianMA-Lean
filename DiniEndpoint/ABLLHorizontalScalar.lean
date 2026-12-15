module
public import DiniEndpoint.ABAbsorption
import Mathlib.Tactic.GCongr

/-! The one-sided drift survives the horizontal estimate with its sign. -/

@[expose] public section
noncomputable section
namespace MAKH.AB.Auxiliary
set_option maxHeartbeats 2000000

theorem horizontal_scalar
    {L U R A Z W χ c B F t μ β k d g Y l₁ l₂ l : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hμ : t ≤ μ) (hβ : μ ≤ β)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 ≤ B) (hχ : 0 ≤ χ)
    (hk : 0 ≤ k) (hr : L^2*k ≤ t)
    (hU : R ≤ U) (hA : A ≤ U) (hW : W ≤ Z)
    (hD : (1+χ)*max d 0 ≤ U)
    (hY : t*c*B - (g+W*β) ≤ t*Y)
    {a : ℝ} (h₁ : -(A*μ + a) - R*k*F ≤ l₁)
    (h₂ : l₂ ≤ k*d*(1+B+χ*β/t))
    (he : l = Y + L/t*l₁ - L/t*l₂) :
    -(t*l) ≤ g + Z*β - c*(t*B) + L*(U*μ+a) +
      U*(1/L+√μ)*(t*F) + U/L*(t*B + 3*β) := by
  have hμ' := ht.le.trans hμ
  have hβ' := hμ'.trans hβ
  have hU' := hR.trans hU
  have h₃ : L*k ≤ t/L := by
    rw [le_div_iff₀ hL]
    linarith only [hr]
  have h₄ : L*(R*k*F) ≤ U*(1/L+√μ)*(t*F) := by
    calc
      _ = R*(L*k)*F := by ring
      _ ≤ U*(t/L)*F := by gcongr
      _ = U*(1/L)*(t*F) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h₅ : t+t*B+χ*β ≤ (1+χ)*(t*B+3*β) := by
    linarith only [hβ',hμ,hβ,mul_nonneg hχ hβ',mul_nonneg hχ (mul_nonneg ht.le hB)]
  have h₆ : L*l₂ ≤ U/L*(t*B+3*β) := by
    calc
      _ ≤ L*(k*d*(1+B+χ*β/t)) := mul_le_mul_of_nonneg_left h₂ hL.le
      _ = L*k*d*(1+B+χ*β/t) := by ring
      _ ≤ (t/L)*max d 0*(1+B+χ*β/t) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_max_left d 0) (by positivity : 0 ≤ L*k)).trans (mul_le_mul_of_nonneg_right h₃ (le_max_right d 0))) (by positivity)
      _ = (max d 0/L)*(t+t*B+χ*β) := by field_simp
      _ ≤ (max d 0/L)*((1+χ)*(t*B+3*β)) := by gcongr
      _ = ((1+χ)*max d 0)/L*(t*B+3*β) := by ring
      _ ≤ _ := by gcongr
  rw [he,mul_sub,mul_add,← mul_assoc t (L/t),← mul_assoc t (L/t),mul_div_cancel₀ _ ht.ne']
  linarith only [hY,h₄,h₆,mul_le_mul_of_nonneg_left h₁ hL.le,
    mul_le_mul_of_nonneg_right hW hβ',mul_le_mul_of_nonneg_right hA (mul_nonneg hL.le hμ')]

end MAKH.AB.Auxiliary
