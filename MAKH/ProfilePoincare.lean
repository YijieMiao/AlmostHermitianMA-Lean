module

public import MAKH.ProfileCost
public import MAKH.ProfileLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! MA §3.4. Recovering the affine profile from its differentiated estimate. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real

namespace MAKH.Profile

private theorem mean_le {f : ℝ → ℝ} {A : ℝ} (hf : Integrable f intervalLaw)
    (hs : Integrable (fun t => f t ^ 2) intervalLaw) (ha : 0 ≤ A)
    (hb : (∫ t, f t ^ 2 ∂intervalLaw) ≤ A ^ 2) :
    (∫ t, f t ∂intervalLaw) ≤ A := by
  let m := ∫ t, f t ∂intervalLaw
  have hn : 0 ≤ ∫ t, f t^2 - (2*m)*f t + m^2 ∂intervalLaw :=
    integral_nonneg (fun t => by
      change (0 : ℝ) ≤ f t^2 - (2*m)*f t + m^2
      nlinarith [sq_nonneg (f t-m)])
  have ht : Integrable (fun t => f t^2 - (2*m)*f t) intervalLaw := hs.sub (hf.const_mul _)
  rw [integral_add ht (integrable_const _), integral_sub hs
    (hf.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul] at hn
  change 0 ≤ (∫ t, f t^2 ∂intervalLaw) - (2*m)*m + m^2 at hn
  change m ≤ A
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : ℝ → E} {v : E} {A : ℝ}

private theorem law_int {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hc : ContinuousOn f (Icc (-1 : ℝ) 1)) : Integrable f intervalLaw := by
  unfold intervalLaw
  exact (hc.integrableOn_Icc (μ := volume)).smul_measure (by simp)

/-- A centered profile on the closed interval satisfies the pointwise estimate
at every point, including both endpoints. -/
theorem interval_poincare (hh : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 h z)
    (hm : (∫ t, h t ∂intervalLaw) = 0) (ha : 0 ≤ A)
    (hb : (∫ t, ‖deriv h t - v‖ ^ 2 ∂intervalLaw) ≤ A ^ 2) :
    ∀ z ∈ Icc (-1 : ℝ) 1, ‖h z - z • v‖ ≤ 2 * A := by
  let D := fun t => deriv h t - v
  let w := fun t : ℝ => h t - t • v
  have hc : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn D (Icc (-1 : ℝ) 1) := by
    intro t ht
    have ht' : ContinuousAt (deriv h) t :=
      ((hh t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact (ht'.sub continuousAt_const).continuousWithinAt
  have hw (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt w (D t) t := by
    have hi :=
      ((hh t ht).differentiableAt one_ne_zero).hasDerivAt.sub ((hasDerivAt_id' t).smul_const v)
    rw [one_smul] at hi
    exact hi
  have hmean := mean_le (law_int hd.norm) (law_int (hd.norm.pow 2)) ha hb
  rw [integral_intervalLaw, smul_eq_mul] at hmean
  have hi := law_int hc
  have hj := (intervalLaw_memLp.integrable (by norm_num)).smul_const v
  have hwm : (∫ t, w t ∂intervalLaw) = 0 := by
    unfold w
    rw [integral_sub hi hj, integral_smul_const, hm, intervalLaw_mean, zero_smul, sub_zero]
  intro z hz
  have he : (∫ t, w z - w t ∂intervalLaw) = w z := by
    have hwi : Integrable w intervalLaw := hi.sub hj
    rw [integral_sub (integrable_const _) hwi, hwm, integral_const, probReal_univ,
      one_smul, sub_zero]
  change ‖w z‖ ≤ _
  rw [← he]
  suffices hn : ∀ᵐ t ∂intervalLaw, ‖w z - w t‖ ≤ 2 * A by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hn
  filter_upwards [intervalLaw_bound] with t ht
  have hsub : uIcc t z ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc (abs_le.mp ht) hz
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hw y (hsub hy)) (hd.mono hsub).intervalIntegrable
  have hf : (∫ s in uIoc t z, ‖D s‖) ≤ ∫ s in Icc (-1:ℝ) 1, ‖D s‖ :=
    setIntegral_mono_set hd.norm.integrableOn_Icc (ae_of_all _ fun s => norm_nonneg _)
      (Eventually.of_forall fun _ hs => hsub (uIoc_subset_uIcc hs))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)] at hf
  rw [← hft]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (hf.trans ?_)
  linarith

/-- The L² estimate with the exact factor 1/σ. Orthogonal projection
gives this bound without requiring a choice of coordinates in the target. -/
theorem interval_coeff_L2 (hl : MemLp h 2 intervalLaw) (v : E) :
    ‖coeff intervalLaw id h - v‖ ≤
      √(∫ z, ‖h z - z • v‖ ^ 2 ∂intervalLaw) / √(1/3) := by
  have hσ : 0 < √(1/3) := by positivity
  have hs : (∫ x, (id x : ℝ) ^ 2 ∂intervalLaw) = √(1/3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    exact intervalLaw_second
  have hz : MemLp (id : ℝ → ℝ) 2 intervalLaw := intervalLaw_memLp
  have hres : 0 ≤ ∫ t, ‖h t - id t • coeff intervalLaw id h‖ ^ 2 ∂intervalLaw :=
    integral_nonneg fun _ => sq_nonneg _
  have he := projection_identity hz hl hσ hs v
  apply (le_div_iff₀ hσ).mpr
  rw [mul_comm]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact (le_add_of_nonneg_left hres).trans he.symm.le

/-- The least-squares coefficient, the projected residual and the center
are all controlled with numerical constants independent of the profile. -/
theorem interval_almost_line (hh : ∀ z ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 h z)
    (hm : (∫ t, h t ∂intervalLaw) = 0) (ha : 0 ≤ A)
    (hb : (∫ t, ‖deriv h t - v‖ ^ 2 ∂intervalLaw) ≤ A ^ 2) :
    ‖coeff intervalLaw id h - v‖ ≤ 2 * A / √(1/3) ∧
    (∀ z ∈ Icc (-1 : ℝ) 1, ‖h z - z • coeff intervalLaw id h‖ ≤ 2*A + 2*A / √(1/3)) ∧
    ‖h 0‖ ≤ 2*A := by
  have hp := interval_poincare hh hm ha hb
  have hc : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    fun t ht => (hh t ht).continuousAt.continuousWithinAt
  have hl : MemLp h 2 intervalLaw :=
    (memLp_two_iff_integrable_sq_norm (law_int hc).aestronglyMeasurable).mpr
      (law_int (hc.norm.pow 2))
  have hw : ContinuousOn (fun t : ℝ => h t - t • v) (Icc (-1 : ℝ) 1) :=
    hc.sub (continuousOn_id.smul continuousOn_const)
  have hint : (∫ t, ‖h t - t • v‖ ^ 2 ∂intervalLaw) ≤ (2*A)^2 := by
    have he := integral_mono_ae (law_int (hw.norm.pow 2)) (integrable_const ((2*A)^2))
      (intervalLaw_bound.mono fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hp t (abs_le.mp ht)) 2)
    rw [integral_const, probReal_univ, one_smul] at he
    exact he
  have hv : ‖coeff intervalLaw id h - v‖ ≤ 2 * A / √(1/3) := by
    refine (interval_coeff_L2 hl v).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hint⟩
  refine ⟨hv, ?_, ?_⟩
  · intro z hZ
    refine (norm_sub_le_norm_sub_add_norm_sub _ (z • v) _).trans (add_le_add (hp z hZ) ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hZ)).trans hv
  · simpa using hp 0 (by norm_num)

end MAKH.Profile
