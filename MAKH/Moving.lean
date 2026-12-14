module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : ℝ → E →L[ℝ] E} {J V : ℝ → E} {t C r : ℝ}


/-!
# Jacobi estimates in a parallel frame

MA, lines 1188–1204 and KH, lines 1151–1174. We start from the variable
coefficient Jacobi equation, allowing arbitrary initial position and velocity
simultaneously. The estimates hold in any real Banach space. A separate
geometric step is needed to construct the parallel frame on a manifold.
-/

/-- The linear Jacobi equation in a parallel frame on the unit parameter
interval. For the curvature sign convention of the manuscripts, the
coefficient acts by `v ↦ R(v,γ')γ'`. -/
def IsJacobi (A : ℝ → E →L[ℝ] E) (J V : ℝ → E) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (V t) t) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (-(A t (J t))) t

/-- Exact Volterra formula, derived by differentiating the auxiliary field
`s ↦ J s + (t-s) • V s`. It holds also at the endpoints. -/
theorem jacobi_integral (hA : ContinuousOn A (Icc 0 1)) (h : IsJacobi A J V)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    J t - (J 0 + t • V 0) = -(∫ s in (0 : ℝ)..t, (t-s) • A s (J s)) := by
  let Y := fun s : ℝ => J s + (t-s) • V s
  have hs : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  have hd (s : ℝ) (hs' : s ∈ uIcc (0 : ℝ) t) :
      HasDerivAt Y (-((t-s) • A s (J s))) s := by
    rw [uIcc_of_le ht.1] at hs'
    have d := (h.1 s (hs hs')).add
      (((hasDerivAt_id' s).const_sub t).smul (h.2 s (hs hs')))
    simp only [smul_neg, neg_smul, one_smul] at d
    convert d using 1
    abel
  have hc : ContinuousOn (fun s => -((t-s) • A s (J s))) (Icc 0 t) :=
    ((continuousOn_const.sub continuousOn_id).smul
      ((hA.clm_apply (HasDerivAt.continuousOn h.1)).mono hs)).neg
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc ht.1)
  simpa only [intervalIntegral.integral_neg, Y, sub_self, sub_zero, zero_smul, add_zero]
    using eq.symm

/-- The deviation of the velocity is the integral of the curvature term. -/
theorem jacobi_velocity_integral (hA : ContinuousOn A (Icc 0 1)) (h : IsJacobi A J V)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    V t - V 0 = -(∫ s in (0 : ℝ)..t, A s (J s)) := by
  have hs : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  have hd (s : ℝ) (hs' : s ∈ uIcc (0 : ℝ) t) : HasDerivAt V (-(A s (J s))) s := by
    rw [uIcc_of_le ht.1] at hs'
    exact h.2 s (hs hs')
  have hc := ((hA.clm_apply (HasDerivAt.continuousOn h.1)).mono hs).neg
  simpa only [intervalIntegral.integral_neg] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable_of_Icc ht.1)).symm

omit [CompleteSpace E] in
private theorem integral_estimate {f : ℝ → E} (ht : 0 ≤ t) {M : ℝ}
    (hm : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ M) :
    ‖-(∫ s in (0 : ℝ)..t, f s)‖ ≤ M * t := by
  rw [norm_neg]
  have hb (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) t) : ‖f s‖ ≤ M := by
    rw [uIoc_of_le ht] at hs
    exact hm _ (Ioc_subset_Icc_self hs)
  simpa only [sub_zero, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

private theorem jacobi_remainder (hA : ContinuousOn A (Icc 0 1)) (h : IsJacobi A J V)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C)
    {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖J s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖J t - (J 0 + t • V 0)‖ ≤ C * M * t ^ 2 := by
  rw [jacobi_integral hA h ht, sq, ← mul_assoc]
  apply integral_estimate ht.1
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), mul_comm]
  refine mul_le_mul ?_ (sub_le_self t hs.1) (sub_nonneg.mpr hs.2) ?_
  · exact ((A s).le_opNorm _).trans (mul_le_mul (hC s hs') (hM s hs')
      (norm_nonneg _) ((norm_nonneg _).trans (hC s hs')))
  · exact mul_nonneg ((norm_nonneg _).trans (hC s hs')) ((norm_nonneg _).trans (hM s hs'))


/-- The maximum of the actual solution is bounded solely by its initial data.
The proof takes a maximum before absorbing the small coefficient. -/
theorem jacobi_sup (hA : ContinuousOn A (Icc 0 1)) (h : IsJacobi A J V)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C) (hsmall : C ≤ 1 / 2)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖J t‖ ≤ 2 * (‖J 0‖ + ‖V 0‖) := by
  obtain ⟨u, hu, humax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (HasDerivAt.continuousOn h.1).norm
  have hmax (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖J s‖ ≤ ‖J u‖ := humax hs
  have hlin : ‖J 0 + u • V 0‖ ≤ ‖J 0‖ + ‖V 0‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hc0 := (norm_nonneg _).trans (hC u hu)
  have hrem := jacobi_remainder hA h hC hmax hu
  have hhalf : C * ‖J u‖ * u ^ 2 ≤ (1 / 2) * ‖J u‖ :=
    (mul_le_of_le_one_right (mul_nonneg hc0 (norm_nonneg _))
      (pow_le_one₀ hu.1 hu.2)).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hstep := (norm_le_norm_sub_add (J u) (J 0 + u • V 0)).trans
    (add_le_add (hrem.trans hhalf) hlin)
  exact (hmax _ ht).trans (by linarith only [hstep])

/-- Analytic content of the first endpoint jet estimate. All constants are
independent of the coefficient, scale and initial data. The derivative
hypotheses are just the first order system for the Jacobi equation. -/
theorem jacobi_estimates (hA : ContinuousOn A (Icc 0 1)) (h : IsJacobi A J V)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C * r ^ 2) (hsmall : C * r ^ 2 ≤ 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖J t - (J 0 + t • V 0)‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) * t ^ 2 ∧
    ‖V t - V 0‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) * t ∧
    ‖deriv V t‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) := by
  have hm := jacobi_sup hA h hC hsmall
  have hforce (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖A s (J s)‖ ≤ 2 * C * r ^ 2 * (‖J 0‖ + ‖V 0‖) := by
    have hc := (norm_nonneg _).trans (hC s hs)
    exact ((A s).le_opNorm (J s)).trans
      ((mul_le_mul (hC s hs) (hm s hs) (norm_nonneg _) hc).trans_eq (by ring))
  refine ⟨(jacobi_remainder hA h hC hm ht).trans_eq (by ring), ?_, ?_⟩
  · rw [jacobi_velocity_integral hA h ht]
    exact integral_estimate ht.1 fun s hs => hforce s ⟨hs.1, hs.2.trans ht.2⟩
  · rw [(h.2 t ht).deriv, norm_neg]
    exact hforce t ht

/-- Operator norm form, for initial data `(X,0)` and `(0,X)`, respectively.
Each of the two equations needs only one of these data, encoded by `horizontal`.
The operator `B` is the time-one value in the fixed frame. -/
theorem jacobi_operator (hA : ContinuousOn A (Icc 0 1))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C * r ^ 2) (hsmall : C * r ^ 2 ≤ 1 / 2)
    (horizontal : Bool) (B : E →L[ℝ] E)
    (hB : ∀ X : E, ∃ J V : ℝ → E, IsJacobi A J V ∧
      J 0 = (if horizontal then X else 0) ∧
      V 0 = (if horizontal then 0 else X) ∧ J 1 = B X) :
    ‖B - ContinuousLinearMap.id ℝ E‖ ≤ 2 * C * r ^ 2 := by
  have hc := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  apply ContinuousLinearMap.opNorm_le_bound
  · rw [mul_assoc]
    exact mul_nonneg zero_le_two hc
  intro X
  obtain ⟨J, V, h, hx, hu, h1⟩ := hB X
  have hb := (jacobi_estimates hA h hC hsmall (right_mem_Icc.mpr zero_le_one)).1
  rw [h1, hx, hu] at hb
  cases horizontal <;> simpa using hb


end MAKH.Moving

