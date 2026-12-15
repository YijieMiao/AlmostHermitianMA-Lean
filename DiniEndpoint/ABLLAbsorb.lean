module
public import DiniEndpoint.ABAbsorption
import Mathlib.Tactic.GCongr

/-! The scalar estimate for the weighted Hessian at high points. -/

@[expose] public section
noncomputable section
namespace MAKH.AB

set_option maxHeartbeats 1800000

theorem high_absorption
    {B C P l p κ ε₀ A n h S G T W F z e q Lφ Lq Y LY : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hP : 0 < P) (hl : 0 < l)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (hκ'' : B*κ^2 ≤ κ/4)
    (hε : B*ε₀ ≤ 1/2) (hA : 1 ≤ A) (hA' : B/ε₀+B*κ ≤ A/2) (hp : B ≤ p)
    (hh : 1 ≤ h) (hS : l/(2*C) ≤ S)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (herr : n*A*h + B*A^2*h^2*P/l ≤ κ*(l/(2*C))/P/2)
    (hlog : -4*(ε₀/h)*q - l⁻¹*W - B/(ε₀/h)*F + z ≤ Lq)
    (hgrad : 4*(ε₀/h)*q + l⁻¹*W ≤ B*T + B*κ^2*S/P + B*ε₀*A^2*h*G + B*A^2*h^2*P/l)
    (hphi : κ*(S/P - B*F - 2*e) + A*h*(F-n) + A^2*h*G ≤ Lφ)
    (hchain : LY = p*Y*(Lq+Lφ) + p^2*Y*T) :
    κ/(8*C)*Y*(F+G+l/P) + p*Y*(z-κ*(2*e)) ≤ LY := by
  have hC' := zero_lt_one.trans_le hC
  have hS' : 0 ≤ S/P := div_nonneg ((by positivity : 0 ≤ l/(2*C)).trans hS) hP.le
  have he : n*A*h + B*A^2*h^2*P/l ≤ κ*(S/P)/2 := by
    apply herr.trans
    rw [mul_div_assoc κ (l/(2*C)) P]
    gcongr
  have ha := absorb_log (T:=T) (L:=Lq+Lφ) (z:=z-κ*(2*e))
    hκ hA hh hF hG hS' (zero_le_one.trans hB) hκ'' hε hA' he (by
      rw [div_div_eq_mul_div] at hlog
      rw [mul_div_assoc] at hgrad
      linarith only [hlog,hgrad,hphi])
  have h0 := zero_le_one.trans (hB.trans hp)
  have hpow := power_absorption (H:=F/2+G/2+κ*(S/P)/4) (R:=z-κ*(2*e))
    hY h0 hp hT (by linarith only [ha] : -B*T + (F/2+G/2+κ*(S/P)/4) + (z-κ*(2*e)) ≤ Lq+Lφ)
    hchain
  have hm : κ/(8*C) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hC,hκ']
  have hn : κ/(8*C)*(l/P) ≤ κ*(S/P)/4 := by
    calc
      _ = κ*(l/(2*C)/P)/4 := by ring
      _ ≤ _ := by gcongr
  have hk : κ/(8*C)*(F+G+l/P) ≤ F/2+G/2+κ*(S/P)/4 := by
    linarith only [hn,mul_le_mul_of_nonneg_right hm hF,mul_le_mul_of_nonneg_right hm hG]
  have hk' := hk.trans (le_mul_of_one_le_left (by positivity) (hB.trans hp))
  linarith only [hpow,mul_le_mul_of_nonneg_right hk' hY]

end MAKH.AB
