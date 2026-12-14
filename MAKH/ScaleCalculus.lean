module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scale functions of the Monge–Ampère paper, lemma (gauge)

Given an integrable majorant, we work on the punctured interval (0,R). In
particular the fundamental theorem at a positive endpoint does not require
continuity of the integrand at the singular endpoint 0.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace MAKH

/-- Dini integral of the gauge. -/
noncomputable def gaugeI (θ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, θ t / t

/-- The distance correction for degree j. -/
noncomputable def gaugePsi (θ : ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  r ^ j * Real.exp (-gaugeI θ r)

variable {θ : ℝ → ℝ} {R r : ℝ}

private theorem gauge_integrable (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hr : r ∈ Ioo 0 R) : IntervalIntegrable (fun t ↦ θ t / t) volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr
    (hi.mono_set (Ioc_subset_Ioc le_rfl hr.2.le))

/-- For 0 < t < r we compare θ(t)/t to the constant 1/√r. -/
theorem gaugeI_lower (hR : 0 < R) (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R))
    (hl : ∀ᶠ t in 𝓝[>] 0, √t ≤ θ t) :
    ∀ᶠ r in 𝓝[>] 0, √r ≤ gaugeI θ r := by
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  filter_upwards [Ioo_mem_nhdsGT hR, Ioo_mem_nhdsGT ha] with r hr hr'
  calc
    √r = ∫ _ in (0 : ℝ)..r, √r / r := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hr.1.ne']
    _ ≤ gaugeI θ r := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hr.1.le intervalIntegrable_const
        (gauge_integrable hi hr)
      intro t ht
      calc
        √r / r ≤ √t / t := by
          rw [Real.sqrt_div_self', Real.sqrt_div_self']
          exact one_div_le_one_div_of_le (Real.sqrt_pos.2 ht.1) (Real.sqrt_le_sqrt ht.2.le)
        _ ≤ θ t / t := div_le_div_of_nonneg_right (hsub ⟨ht.1, ht.2.trans hr'.2⟩) ht.1.le

theorem gaugeI_hasDerivAt (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (gaugeI θ) (θ r / r) r := by
  have hf : ContinuousOn (fun t ↦ θ t / t) (Ioi 0) :=
    hc.div continuousOn_id (fun t ht ↦ (show 0 < t from ht).ne')
  exact intervalIntegral.integral_hasDerivAt_right (gauge_integrable hi hr)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi r hr.1)
    (hf.continuousAt (Ioi_mem_nhds hr.1))

theorem gaugePsi_pos (θ : ℝ → ℝ) (j : ℕ) (hr : 0 < r) : 0 < gaugePsi θ j r :=
  mul_pos (pow_pos hr _) (Real.exp_pos _)

/-- First-order equation, also valid for any natural degree. -/
theorem gaugePsi_hasDerivAt (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) (j : ℕ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (gaugePsi θ j) (((j : ℝ) - θ r) * gaugePsi θ j r / r) r := by
  have hI := gaugeI_hasDerivAt hc hi hr
  have h := (hasDerivAt_pow j r).mul hI.neg.exp
  have hp : (j : ℝ) * r ^ (j - 1) * r = (j : ℝ) * r ^ j := by
    cases j with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  have hd : (j : ℝ) * r ^ (j - 1) * Real.exp (-gaugeI θ r) +
      r ^ j * (Real.exp (-gaugeI θ r) * -(θ r / r)) =
      ((j : ℝ) - θ r) * gaugePsi θ j r / r := by
    unfold gaugePsi
    rw [eq_div_iff hr.1.ne', add_mul, mul_right_comm _ _ r, hp]
    have hr0 := hr.1.ne'
    field_simp
    ring
  rw [← hd]
  exact h

/-- The purely differential identity for the normalized second derivative. -/
theorem normalized_second_derivative {ψ : ℝ → ℝ}
    (hψ : DifferentiableAt ℝ ψ r) (hd : DifferentiableAt ℝ (deriv ψ) r) (hn : ψ r ≠ 0) :
    let p := fun t ↦ t * deriv ψ t / ψ t
    r ^ 2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r := by
  have hp := ((hasDerivAt_id' r).fun_mul hd.hasDerivAt).fun_div hψ.hasDerivAt hn
  dsimp only
  rw [hp.deriv]
  field_simp
  ring

/-- Pointwise form of (pq). The derivative of ψ is differentiable because
its first-order formula holds in an open neighbourhood, not only at r. -/
theorem gauge_pq (hs : DifferentiableOn ℝ θ (Ioi 0)) (hm : Monotone θ)
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) (j : ℕ) (hr : r ∈ Ioo 0 R) :
    let ψ := gaugePsi θ j
    let p := fun t ↦ t * deriv ψ t / ψ t
    p r = (j : ℝ) - θ r ∧
      r ^ 2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
        r * deriv p r ≤ 0 := by
  let ψ := gaugePsi θ j
  let p := fun t ↦ t * deriv ψ t / ψ t
  have hθ := hs.differentiableAt (Ioi_mem_nhds hr.1)
  have hψ := (gaugePsi_hasDerivAt hs.continuousOn hi j hr).differentiableAt
  have he : deriv ψ =ᶠ[𝓝 r] fun t ↦ ((j : ℝ) - θ t) * ψ t / t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (gaugePsi_hasDerivAt hs.continuousOn hi j ht).deriv
  have hd : DifferentiableAt ℝ (deriv ψ) r := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    exact ((hθ.const_sub (j : ℝ)).mul hψ).div differentiableAt_id hr.1.ne'
  have hp : p =ᶠ[𝓝 r] fun t ↦ (j : ℝ) - θ t := by
    filter_upwards [he, Ioi_mem_nhds hr.1] with t ht ht0
    have ht' : t ≠ 0 := (show 0 < t from ht0).ne'
    have hψ' : ψ t ≠ 0 := (gaugePsi_pos θ j ht0).ne'
    unfold p
    rw [ht, mul_div_cancel₀ _ ht', mul_div_cancel_right₀ _ hψ']
  have hpd : deriv p r = -deriv θ r := hp.deriv_eq.trans (hθ.hasDerivAt.const_sub (j : ℝ)).deriv
  refine ⟨hp.self_of_nhds, normalized_second_derivative hψ hd (gaugePsi_pos θ j hr.1).ne', ?_⟩
  change r * deriv p r ≤ 0
  rw [hpd]
  exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (neg_nonpos.mpr hm.deriv_nonneg)

/-- Dini integral lower bound and identities for both scales in the paper. -/
theorem gauge_calculus {θ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hm : Monotone θ)
    (hi : IntegrableOn (fun t => θ t / t) (Ioc 0 R)) (hl : ∀ᶠ t in 𝓝[>] 0, √t ≤ θ t) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) ∧
      ∀ j : ℕ, j = 1 ∨ j = 2 → ∀ᶠ r in 𝓝[>] 0,
        let ψ := gaugePsi θ j
        let p := fun t => t * deriv ψ t / ψ t
        p r = (j : ℝ) - θ r ∧
          r ^ 2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
          r * deriv p r ≤ 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ?_⟩
  · simpa only [one_mul] using gaugeI_lower hR hi hl
  · intro j _
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact gauge_pq (hs.differentiableOn (by simp)) hm hi j hr

end MAKH
