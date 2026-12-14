module

public import MAKH.GaugeMellinBound

@[expose] public section
open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.MellinGauge
variable {f ζ : ℝ → ℝ} {r R : ℝ}
set_option maxHeartbeats 550000

/-- A single constant, chosen from the kernel before the input function
and the right endpoint. -/
theorem smooth_deriv_bound (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2)
    (hn : ∀ s, 0 ≤ ζ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (f : ℝ → ℝ), MonotoneOn f (Ioc 0 R) →
      (∀ t ∈ Ioc 0 R, 0 ≤ f t) → IntegrableOn (fun t => f t / t) (Ioc 0 R) →
      ∀ r ∈ Ioo 0 (R/2), 0 ≤ r * deriv (smooth f ζ) r ∧
        r * deriv (smooth f ζ) r ≤ C * f (2*r) := by
  let C := ∫ s in Ioc (1:ℝ) 2, ‖delta ζ s‖
  have hp : 0 ≤ C := integral_nonneg fun s => norm_nonneg _
  have hc : Continuous (delta ζ) :=
    hζ.continuous.add (continuous_id.mul (hζ.continuous_deriv (by simp)))
  have hδ : IntegrableOn (fun s => ‖delta ζ s‖) (Ioc 1 2) :=
    (hc.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨C+1,by linarith,?_⟩
  intro R f hm hpos hi r hr
  have h' : 2*r ∈ Ioc 0 R := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  constructor
  · apply mul_nonneg hr.1.le
    rw [← derivWithin_of_mem_nhds (Ioc_mem_nhds hr.1 hr.2)]
    exact (smooth_mono hm hζ.continuous hn).derivWithin_nonneg
  · rw [(smooth_deriv hi hζ h hr).deriv,mul_div_cancel₀ _ hr.1.ne']
    refine (le_abs_self _).trans ?_
    rw [abs_neg,← Real.norm_eq_abs]
    unfold smooth
    refine (norm_integral_le_of_norm_le (hδ.mul_const (f (2*r))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s*r ∈ Ioc 0 R := ⟨mul_pos (zero_lt_one.trans hs.1) hr.1,
        (mul_le_mul_of_nonneg_right hs.2 hr.1.le).trans h'.2⟩
      rw [norm_mul,Real.norm_of_nonneg (hpos _ hs'),mul_comm]
      exact mul_le_mul_of_nonneg_left (hm hs' h'
        (mul_le_mul_of_nonneg_right hs.2 hr.1.le)) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hpos _ h')

theorem smooth_deriv_limit (hR : 0 < R) (hm : MonotoneOn f (Ioc 0 R))
    (hp : ∀ t ∈ Ioc 0 R, 0 ≤ f t) (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hn : ∀ s, 0 ≤ ζ s) :
    Tendsto (fun r => r * deriv (smooth f ζ) r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := smooth_deriv_bound hζ h hn
  have hd : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
          ((continuous_const.mul continuous_id).tendsto (0:ℝ)) : Tendsto (fun r : ℝ => 2*r)
            (𝓝[>] 0) (𝓝 (2*0)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (by norm_num) hr
  have hh : Tendsto (fun r : ℝ => C * f (2*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((dini_limit_zero hR hm hp hi).comp hd).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
    exact (hC R f hm hp hi r hr).1
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
    exact (hC R f hm hp hi r hr).2

/-- The actual cutoff series of the manuscript and its multiplicative
convolution. No continuity of the original modulus is used. -/
theorem of_raw {ρ : ℝ → ℝ} (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hl : ∀ t ∈ Ioc 0 R, √t ≤ ρ t) (hi : IntegrableOn (fun t => ρ t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hn : ∀ s, 0 ≤ ζ s)
    (h1 : (∫ s in Ioc (1:ℝ) 2, ζ s) = 1) :
    ∃ a : ℕ → ℝ, StrictAnti a ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ i, a i ∈ Ioc 0 R ∧
        (∫ t in Ioc 0 R, min (ρ t) (ρ (a i)) / t) ≤ (1/2:ℝ)^(i+1)) ∧
      let f := rawGauge ρ a
      let θ := smooth f ζ
      ContDiffOn ℝ ∞ θ (Ioo 0 (R/2)) ∧ MonotoneOn θ (Ioc 0 (R/2)) ∧
      (∀ r ∈ Ioc 0 (R/2), 0 < θ r ∧ f r ≤ θ r ∧ θ r ≤ f (2*r)) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧ ρ =o[𝓝[>] 0] θ ∧
      (∀ r ∈ Ioo 0 (R/2), r * deriv θ r =
        -(∫ s in Ioc (1:ℝ) 2, f (s*r) * (ζ s + s * deriv ζ s))) ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Ioc 0 (R/2), Real.log 2 * θ (r/2) ≤ gaugeI θ r := by
  obtain ⟨a,ha,ha0,hr,hs,hmo,hi',_,_,ht⟩ := rawGauge_exists hR hm hl hi
  let f := rawGauge ρ a
  have hρ (t) (hx : t ∈ Ioc 0 R) := (Real.sqrt_pos.mpr hx.1).trans_le (hl t hx)
  have hp (t) (hx : t ∈ Ioc 0 R) : 0 < f t :=
    (lt_min (hρ t hx) (hρ _ (hr 0).1)).trans_le ((hs t hx).le_tsum 0
      (fun i _ => (lt_min (hρ t hx) (hρ _ (hr i).1)).le))
  have hb := fun t ht => smooth_bounds hmo hζ.continuous hn h1 (r:=t) ht
  have hθ (t) (hx : t ∈ Ioc 0 (R/2)) : 0 < smooth f ζ t :=
    (hp t ⟨hx.1,hx.2.trans (half_lt_self hR).le⟩).trans_le (hb t hx).1
  have hp' := fun t hx => (hp t hx).le
  have hint := smooth_dini hR hmo hp' hi' hζ.continuous hn h1
  have hmon := smooth_mono hmo hζ.continuous hn
  refine ⟨a,ha,ha0,fun i => ⟨(hr i).1,(hr i).2.2⟩,smooth_regular hi' hζ h,hmon,
    fun t hx => ⟨hθ t hx,hb t hx⟩,hint,?_,fun _ hx => smooth_identity hi' hζ h hx,
    smooth_deriv_limit hR hmo hp' hi' hζ h hn,
    fun _ hx => gauge_lower hmon (fun _ hy => (hθ _ hy).le) hint hx⟩
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop ε⁻¹), Ioo_mem_nhdsGT (half_pos hR)]
    with t hge hx
  have hpρ := hρ t ⟨hx.1,hx.2.le.trans (half_lt_self hR).le⟩
  have hx' := Ioo_subset_Ioc_self hx
  rw [Real.norm_of_nonneg hpρ.le,Real.norm_of_nonneg (hθ t hx').le]
  exact (inv_mul_le_iff₀ hε).mp (((le_div_iff₀ hpρ).mp hge).trans (hb t hx').1)

end MAKH.MellinGauge
