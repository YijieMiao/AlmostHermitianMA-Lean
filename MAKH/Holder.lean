module

public import MAKH.Dyadic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set MeasureTheory

namespace MAKH

/-- The Dini integral I_p for a power modulus. Integrability is a separate
conclusion so zero cannot be obtained by integrating a divergent function. -/
theorem power_dini {K R α p : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hα : 0 < α) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => (K * t ^ α) ^ p / t) (Ioc 0 R) ∧
      (∫ t in Ioc (0:ℝ) R, (K * t ^ α) ^ p / t) = K ^ p * R ^ (α * p) / (α * p) := by
  have h := mul_pos hα hp
  have hr : -1 < α * p - 1 := by linarith
  have he : EqOn (fun t : ℝ => (K * t ^ α) ^ p / t)
      (fun t => K ^ p * t ^ (α * p - 1)) (Ioc 0 R) := by
    intro t ht
    dsimp
    rw [Real.mul_rpow hK (Real.rpow_nonneg ht.1.le α), ← Real.rpow_mul ht.1.le, Real.rpow_sub_one ht.1.ne',
      mul_div_assoc]
  constructor
  · have hi : IntegrableOn (fun t : ℝ => t ^ (α * p - 1)) (Ioc 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)
    exact IntegrableOn.congr_fun (hi.const_mul (K^p)) he.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul,
      ← intervalIntegral.integral_of_le hR.le,integral_rpow (.inl hr),sub_add_cancel,
      Real.zero_rpow h.ne',sub_zero, ← mul_div_assoc]

theorem holder_root_dini {K R α : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => √(K * t ^ α) / t) (Ioc 0 R) ∧
      (∫ t in Ioc (0:ℝ) R, √(K * t ^ α) / t) = 2 * √K * R ^ (α/2) / α := by
  have h := power_dini hK hR hα (show (0:ℝ) < 1/2 by norm_num)
  simp only [Real.sqrt_eq_rpow]
  refine ⟨h.1,h.2.trans ?_⟩
  rw [show α * (1 / 2) = α / 2 by ring]
  field_simp

end MAKH
