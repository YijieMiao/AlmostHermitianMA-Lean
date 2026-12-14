module

public import MAKH.GaugePower

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.PowerGauge
variable {K α γ β r R : ℝ}
set_option maxHeartbeats 550000

private theorem near_pow_zero (hg : 0 < γ) :
    Tendsto (fun r : ℝ => r^γ) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hg.ne'] using
    (Real.continuous_rpow_const hg.le).continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto

/-- All strictly higher powers are absorbed by the correction. -/
theorem theta_absorb (hg : 0 < γ) (hb : γ < β) :
    (fun r : ℝ => r^β) =o[𝓝[>] 0] theta γ := by
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact fun h => ((theta_pos hg hr).ne' h).elim
  have ht := ((near_pow_zero (sub_pos.mpr hb)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (near_pow_zero hg))).div_const γ
  simp only [zero_mul,zero_div] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [Real.rpow_sub hr.1]
  unfold theta
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private theorem root_add (x y : ℝ) : √(x+y) ≤ √x + √y := by
  apply Real.sqrt_le_iff.mpr
  have hx := (Real.sqrt_le_iff.mp (le_refl (√x))).2
  have hy := (Real.sqrt_le_iff.mp (le_refl (√y))).2
  refine ⟨by positivity, ?_⟩
  nlinarith only [hx, hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- The two functions ϱ used in the first- and second-order arguments
are both little-o of the displayed choice with γ = α/4. -/
theorem both_inputs (hK : 0 ≤ K) (ha : α ∈ Ioo 0 1) :
    (fun r : ℝ => K*r^α + √r) =o[𝓝[>] 0] theta (α/4) ∧
    (fun r : ℝ => √(K*r^α + r)) =o[𝓝[>] 0] theta (α/4) := by
  have hg : 0 < α/4 := by linarith [ha.1]
  have hs : Real.sqrt =o[𝓝[>] 0] theta (α/4) := by
    simpa only [← Real.sqrt_eq_rpow] using
      theta_absorb hg (show α/4 < 1/2 by linarith [ha.2])
  refine ⟨((theta_absorb hg (show α/4 < α by linarith)).const_mul_left K).add hs,?_⟩
  have hα := ((theta_absorb hg (show α/4 < α*(1/2) by linarith)).const_mul_left (√K)).add hs
  refine Asymptotics.isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [hα.def he,self_mem_nhdsWithin] with t ht ht'
  have hnn : 0 ≤ t := (show 0 < t from ht').le
  have hnm : 0 ≤ K*t^α := mul_nonneg hK (Real.rpow_nonneg hnn _)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (root_add _ _).trans ?_
  rw [Real.sqrt_mul hK,Real.sqrt_eq_rpow (t^α),← Real.rpow_mul hnn]
  exact (le_abs_self _).trans ht

theorem psi_pos (hg : 0 < γ) (j : ℕ) (hr : r ∈ Ioo 0 1) : 0 < psi γ j r :=
  mul_pos (pow_pos hr.1 _) (sub_pos.mpr (Real.rpow_lt_one hr.1.le hr.2 hg))

theorem psi_smooth (γ : ℝ) (j : ℕ) : ContDiffOn ℝ ∞ (psi γ j) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  have hs : ContDiffOn ℝ n (fun x : ℝ => x^γ) (Ioi 0) :=
    fun x hx => (Real.contDiffAt_rpow_const (.inl (show 0 < x from hx).ne')).contDiffWithinAt
  exact (contDiffOn_id.pow j).mul (contDiffOn_const.sub hs)

private theorem p_eq (hg : 0 < γ) (j : ℕ) (hr : r ∈ Ioo 0 1) :
    r * deriv (psi γ j) r / psi γ j r = (j : ℝ) - theta γ r := by
  have hx := Real.hasDerivAt_rpow_const (x:=r) (p:=γ) (.inl hr.1.ne')
  have hd := (hasDerivAt_pow j r).mul (hx.const_sub 1)
  have he : deriv (psi γ j) r =
      (j:ℝ)*r^(j-1)*(1-r^γ) + r^j*(-(γ*r^(γ-1))) := hd.deriv
  have hp : (j : ℝ) * r ^ (j - 1) * r = (j : ℝ) * r ^ j := by
    cases j with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  rw [he,Real.rpow_sub_one hr.1.ne',div_eq_iff (psi_pos hg j hr).ne']
  calc
    _ = ((j:ℝ) * r^j)*(1-r^γ) - r^j*(γ*r^γ) := by
      rw [← hp]
      have := hr.1.ne'
      field_simp
      ring
    _ = _ := by
      unfold psi theta
      have := (sub_pos.mpr (Real.rpow_lt_one hr.1.le hr.2 hg)).ne'
      field_simp

/-- Both logarithmic derivative identities for the explicit function,
including monotonicity of p. -/
theorem psi_pq (hg : 0 < γ) (j : ℕ) (hr : r ∈ Ioo 0 1) :
    let ψ := psi γ j
    let p := fun t => t * deriv ψ t / ψ t
    p r = (j:ℝ) - theta γ r ∧
    r^2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
    r * deriv p r ≤ 0 := by
  let p := fun t => t * deriv (psi γ j) t / psi γ j t
  have hp : p =ᶠ[𝓝 r] fun t => (j:ℝ) - theta γ t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact p_eq hg j ht
  have hθ := ((theta_smooth hg).contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hh := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp (psi_smooth γ j)
  have hψ := hh.1.differentiableAt (Ioi_mem_nhds hr.1)
  have hd := (hh.2.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hr.1)
  refine ⟨hp.self_of_nhds,normalized_second_derivative hψ hd (psi_pos hg j hr).ne',?_⟩
  change r * deriv p r ≤ 0
  rw [hp.deriv_eq,(hθ.hasDerivAt.const_sub (j:ℝ)).deriv,mul_neg,theta_derivative hg hr]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1.le _))
    (sq_nonneg _))


/-- Both scale choices of §2.3 in the Hölder case. The restriction on the
endpoints of the differential identities excludes only r = 0 and r = 1.
The Dini integrals for the prescribed data allow the full interval. -/
theorem power_lemma (hK : 0 ≤ K) (ha : α ∈ Ioo 0 1) (hR : R ∈ Ioc 0 1) :
    let Ω := fun t : ℝ => K*t^α
    let γ := α/4
    let θ := theta γ
    IntegrableOn (fun t => (Ω t + √t)/t) (Ioc 0 R) ∧
    IntegrableOn (fun t => √(Ω t+t)/t) (Ioc 0 R) ∧
    (fun t => Ω t + √t) =o[𝓝[>] 0] θ ∧ (fun t => √(Ω t+t)) =o[𝓝[>] 0] θ ∧
    ContDiffOn ℝ ∞ θ (Ioo 0 1) ∧ MonotoneOn θ (Ioo 0 1) ∧
    (∀ t ∈ Ioo 0 1, 0 < θ t) ∧ IntegrableOn (fun t => θ t/t) (Ioc 0 (R/2)) ∧
    Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ r in 𝓝[>] 0, √r ≤ gaugeI θ r) ∧
    ∀ r ∈ Ioo 0 1, gaugeI θ r = -Real.log (1-r^γ) ∧
      ∀ j : ℕ, gaugePsi θ j r = psi γ j r ∧
        let ψ := psi γ j
        let p := fun t => t * deriv ψ t / ψ t
        0 < ψ r ∧ p r = (j:ℝ) - θ r ∧
        r^2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
        r * deriv p r ≤ 0 := by
  let Ω := fun t : ℝ => K*t^α
  have hm : MonotoneOn Ω (Ioc 0 R) := fun _ hx _ _ hxy =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hxy ha.1.le) hK
  obtain ⟨hi,hj⟩ := scale_inputs hR.1 hm (fun _ hx => mul_nonneg hK (Real.rpow_nonneg hx.1.le _))
  have hg : 0 < α/4 := by linarith [ha.1]
  have hI := theta_dini hg (show R/2 ∈ Ioo 0 1 from
    ⟨half_pos hR.1,(half_lt_self hR.1).trans_le hR.2⟩)
  obtain ⟨h1,h2⟩ := both_inputs hK ha
  refine ⟨(hi (power_dini hK hR.1 ha.1 zero_lt_one).1).2.2,
    (hj (power_dini hK hR.1 ha.1 (show (0:ℝ)<1/2 by norm_num)).1).2.2,
    h1,h2,theta_smooth hg,theta_increasing hg,fun _ ht => theta_pos hg ht,hI,
    theta_derivative_limit hg,gaugeI_lower (half_pos hR.1) hI ?_,
    fun _ hr => ⟨integral_theta hg hr,fun j => ⟨gauge_psi hg j hr,
      psi_pos hg j hr,psi_pq hg j hr⟩⟩⟩
  filter_upwards [h1.def zero_lt_one,Ioo_mem_nhdsGT zero_lt_one] with r hh hr
  rw [one_mul,Real.norm_of_nonneg (theta_pos hg hr).le] at hh
  exact (le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg hr.1.le _))).trans
    ((le_abs_self _).trans hh)

end MAKH.PowerGauge
