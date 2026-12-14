module

public import MAKH.TwoPointGauge

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace MAKH.TwoPoint

def strength (K : ℝ) := 9*(5*K)^2+1

def Φ (K s : ℝ) := threshold K / strength K * (1 - Real.exp (-strength K*s))

def weight {X : Type*} (K : ℝ) (φ : X → ℝ) (x : X) := Real.exp (Φ K (φ x))

def rate (K s : ℝ) := threshold K * Real.exp (-strength K*s)

def upper (K C : ℝ) := rate K (-C)

theorem strength_pos (K : ℝ) : 0 < strength K := by unfold strength; positivity

theorem strength_ge (K : ℝ) : 9*(5*K)^2 ≤ strength K :=
  le_add_of_nonneg_right zero_le_one

theorem threshold_pos {K : ℝ} (hK : 0 ≤ K) : 0 < threshold K := by
  unfold threshold
  positivity

theorem Φ_smooth (K : ℝ) : ContDiff ℝ ∞ (Φ K) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id).exp)

theorem Φ_deriv (K : ℝ) : deriv (Φ K) = rate K := by
  funext s
  have h := (((hasDerivAt_id' s).const_mul (-strength K)).exp.const_sub 1).const_mul
    (threshold K / strength K)
  rw [show deriv (Φ K) s = _ from h.deriv]
  unfold rate
  have hb := strength_pos K
  field_simp

theorem Φ_second (K s : ℝ) : deriv (deriv (Φ K)) s = -strength K * rate K s := by
  rw [Φ_deriv]
  have h := (((hasDerivAt_id' s).const_mul (-strength K)).exp).const_mul (threshold K)
  rw [show deriv (rate K) s = _ from h.deriv]
  unfold rate
  ring

variable {K C s : ℝ}

theorem rate_bounds (hK : 0 ≤ K) (hs : -C ≤ s) (hs' : s ≤ 0) :
    threshold K ≤ rate K s ∧ rate K s ≤ upper K C := by
  have hb := strength_pos K
  have ha := threshold_pos hK
  constructor
  · exact le_mul_of_one_le_right ha.le (Real.one_le_exp_iff.mpr (by nlinarith))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ha.le

theorem upper_pos (hK : 0 ≤ K) (C : ℝ) : 0 < upper K C :=
  mul_pos (threshold_pos hK) (Real.exp_pos _)

theorem weight_bounds {X : Type*} {φ : X → ℝ} (hK : 0 ≤ K)
    (hφ : ∀ x, -C ≤ φ x ∧ φ x ≤ 0) (x : X) :
    Real.exp (Φ K (-C)) ≤ weight K φ x ∧ weight K φ x ≤ 1 := by
  obtain ⟨hs,hs'⟩ := hφ x
  have hb := strength_pos K
  have ha := threshold_pos hK
  constructor
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) _)
      (div_nonneg ha.le hb.le))
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg ha.le hb.le) (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by nlinarith))))

theorem weight_continuous {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) (K : ℝ) : Continuous (weight K φ) :=
  Real.continuous_exp.comp ((Φ_smooth K).continuous.comp hφ)

end MAKH.TwoPoint

