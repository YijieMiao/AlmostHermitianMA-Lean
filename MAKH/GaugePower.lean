module

public import MAKH.Modulus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.PowerGauge
variable {K α γ β r R : ℝ}
set_option maxHeartbeats 550000

/-- The explicit scale factor in §2.3. -/
def theta (γ r : ℝ) := γ * r ^ γ / (1 - r ^ γ)

/-- Polynomial power with fractional correction. -/
def psi (γ : ℝ) (j : ℕ) (r : ℝ) := r ^ j * (1 - r ^ γ)

private theorem den_pos (hg : 0 < γ) (hr : r ∈ Ioo 0 1) :
    0 < 1-r^γ := sub_pos.mpr (Real.rpow_lt_one hr.1.le hr.2 hg)

theorem theta_pos (hg : 0 < γ) (hr : r ∈ Ioo 0 1) : 0 < theta γ r :=
  div_pos (mul_pos hg (Real.rpow_pos_of_pos hr.1 _)) (den_pos hg hr)

theorem theta_increasing (hg : 0 < γ) : MonotoneOn (theta γ) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hp := Real.rpow_le_rpow hx.1.le hxy hg.le
  exact div_le_div₀ (mul_nonneg hg.le (Real.rpow_nonneg hy.1.le _))
    (mul_le_mul_of_nonneg_left hp hg.le) (den_pos hg hy)
    (sub_le_sub_left hp _)

theorem theta_smooth (hg : 0 < γ) : ContDiffOn ℝ ∞ (theta γ) (Ioo 0 1) := by
  apply contDiffOn_infty.mpr
  intro n
  have hs : ContDiffOn ℝ n (fun x : ℝ => x^γ) (Ioo 0 1) :=
    fun _ hx => (Real.contDiffAt_rpow_const (.inl hx.1.ne')).contDiffWithinAt
  exact (contDiffOn_const.mul hs).div (contDiffOn_const.sub hs) (fun _ hx => (den_pos hg hx).ne')

theorem theta_dini (hg : 0 < γ) (hR : R ∈ Ioo 0 1) :
    IntegrableOn (fun t => theta γ t / t) (Ioc 0 R) := by
  have ha : IntegrableOn (fun x : ℝ => γ * x^γ / x) (Icc 0 R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    simpa only [Real.rpow_one] using (power_dini hg.le hR.1 hg zero_lt_one).1
  have hb : ContinuousOn (fun x : ℝ => (1 - x^γ)⁻¹) (Icc 0 R) :=
    (continuousOn_const.sub (Real.continuous_rpow_const hg.le).continuousOn).inv₀
      (fun _ hx => (sub_pos.mpr (Real.rpow_lt_one hx.1 (hx.2.trans_lt hR.2) hg)).ne')
  refine IntegrableOn.congr_fun
    ((ha.mul_continuousOn hb isCompact_Icc).mono_set Ioc_subset_Icc_self) ?_ measurableSet_Ioc
  intro x _
  dsimp [theta]
  simp only [div_eq_mul_inv]
  ring

theorem theta_derivative (hg : 0 < γ) (hr : r ∈ Ioo 0 1) :
    r * deriv (theta γ) r = γ^2*r^γ/(1-r^γ)^2 := by
  have hx := Real.hasDerivAt_rpow_const (x:=r) (p:=γ) (.inl hr.1.ne')
  have hd := (hx.const_mul γ).fun_div (hx.const_sub 1) (den_pos hg hr).ne'
  unfold theta
  rw [hd.deriv,Real.rpow_sub_one hr.1.ne']
  have := hr.1.ne'
  have := (den_pos hg hr).ne'
  field_simp
  ring

theorem theta_derivative_limit (hg : 0 < γ) :
    Tendsto (fun r => r * deriv (theta γ) r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r^γ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hg.ne'] using
      (Real.continuous_rpow_const hg.le).continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
  have ht := (h.const_mul (γ^2)).div ((tendsto_const_nhds (x:=(1:ℝ)) |>.sub h).pow 2)
    (by norm_num)
  simp only [mul_zero,sub_zero,one_pow,zero_div] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (theta_derivative hg hr).symm

/-- Integrability at zero is proved before evaluating the primitive. -/
theorem integral_theta (hg : 0 < γ) (hr : r ∈ Ioo 0 1) :
    gaugeI (theta γ) r = -Real.log (1-r^γ) := by
  have h0 (x) (hx : x ∈ Icc (0:ℝ) r) :
      1 - x^γ ≠ 0 := (sub_pos.mpr (Real.rpow_lt_one hx.1 (hx.2.trans_lt hr.2) hg)).ne'
  have hc : ContinuousOn (fun t : ℝ => -Real.log (1-t^γ)) (Icc 0 r) :=
    ((continuousOn_const.sub (Real.continuous_rpow_const hg.le).continuousOn).log h0).neg
  have hd (x) (hx : x ∈ Ioo (0:ℝ) r) :
      HasDerivAt (fun t : ℝ => -Real.log (1-t^γ)) (theta γ x / x) x := by
    have hy := Real.hasDerivAt_rpow_const (x:=x) (p:=γ) (.inl hx.1.ne')
    convert ((hy.const_sub 1).log (h0 _ (Ioo_subset_Icc_self hx))).neg using 1
    rw [Real.rpow_sub_one hx.1.ne']
    unfold theta
    have := hx.1.ne'
    have := h0 _ (Ioo_subset_Icc_self hx)
    field_simp
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr (theta_dini hg hr))
  simpa only [gaugeI,Real.zero_rpow hg.ne',sub_zero,Real.log_one,neg_zero] using ha

theorem gauge_psi (hg : 0 < γ) (j : ℕ) (hr : r ∈ Ioo 0 1) :
    gaugePsi (theta γ) j r = psi γ j r := by
  rw [gaugePsi,integral_theta hg hr,neg_neg,Real.exp_log (den_pos hg hr)]
  rfl

end MAKH.PowerGauge
