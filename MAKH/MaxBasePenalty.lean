module

public import MAKH.MaxBaseCore
public import MAKH.ProfileExclusion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile
variable {θ : ℝ → ℝ} {R S : ℝ}

theorem gaugeI_zero_limit (hR : 0 < R)
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) :
    Tendsto (gaugeI θ) (𝓝[>] 0) (𝓝 0) := by
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hi
  have hc : ContinuousOn (gaugeI θ) (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  have hz := (hc 0 ⟨le_rfl,hR.le⟩).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 R] 0 from
      nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hR))
  rwa [show gaugeI θ 0 = 0 by simp [gaugeI]] at hz

theorem penalty_unit_limit (hR : 0 < R)
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) :
    Tendsto (fun t => penalty θ t / t) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun t => √t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin
      (fun _ h => Real.sqrt_pos.mpr h)⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have ht := Real.continuous_exp.continuousAt.tendsto.comp (((gaugeI_zero_limit hR hi).comp hs).neg)
  rw [neg_zero,Real.exp_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mul_div_cancel_left₀ _ (show 0 < t from ht).ne').symm

theorem penalty_hasDeriv (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    {t : ℝ} (ht : 0 < t) (hr : √t < R) :
    HasDerivAt (penalty θ) ((2-θ √t)*Real.exp (-gaugeI θ √t)/2) t := by
  have h := penalty_derivative (M:=1) (L:=Real.exp (-gaugeI θ √t)) hc hi
    (r:=√t) ⟨Real.sqrt_pos.mpr ht,hr⟩ (by
      simp only [penalty, one_mul,Real.sqrt_sq (Real.sqrt_nonneg _)]
      ring)
  simpa only [one_mul,Real.sq_sqrt ht.le] using h

theorem penalty_increases (hR : 0 < R) (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hS : √S < R)
    (hp : ∀ r ∈ Ioc 0 √S, 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r)) :
    (∀ t ∈ Ioc 0 S, ContinuousAt (penalty θ) t) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ S → (t-s)/2 ≤ penalty θ t - penalty θ s := by
  have hd (t : ℝ) (ht : t ∈ Ioc 0 S) := penalty_hasDeriv hc hi ht.1
    ((Real.sqrt_le_sqrt ht.2).trans_lt hS)
  refine ⟨fun t ht => (hd t ht).continuousAt,?_⟩
  have hcont : ContinuousOn (penalty θ) (Icc 0 S) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|ht'
    · have hz := penalty_unit_limit hR hi
      have hx : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      have h0 : ContinuousWithinAt (penalty θ) (Ioi 0) 0 := by
        change Tendsto _ _ _
        rw [show penalty θ 0 = 1*0 by simp [penalty]]
        apply (hz.mul hx).congr'
        filter_upwards [self_mem_nhdsWithin] with t h
        exact div_mul_cancel₀ _ (show 0 < t from h).ne'
      exact (continuousWithinAt_Ioi_iff_Ici.mp h0).mono Icc_subset_Ici_self
    exact (hd _ ⟨ht',ht.2⟩).continuousAt.continuousWithinAt
  have hh := (convex_Icc (0:ℝ) S).mul_sub_le_image_sub_of_le_deriv hcont (C:=1/2)
  rw [interior_Icc] at hh
  intro s t hs hst ht
  rw [div_eq_inv_mul,← one_div]
  apply hh _ _ _ ⟨hs,hst.trans ht⟩ _ ⟨hs.trans hst,ht⟩ hst
  · exact fun x hx => (hd x ⟨hx.1,hx.2.le⟩).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x ⟨hx.1,hx.2.le⟩).deriv]
    exact div_le_div_of_nonneg_right
      (hp _ ⟨Real.sqrt_pos.mpr hx.1,Real.sqrt_le_sqrt hx.2.le⟩) (by norm_num)
end MAKH.Profile
