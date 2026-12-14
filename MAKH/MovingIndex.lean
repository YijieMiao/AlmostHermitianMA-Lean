module

public import MAKH.Moving
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The comparison field for the moving endpoints (MA, lines 594–625)

Work in a parallel orthonormal frame, with the terminal vector already
transported back to the initial tangent space. The interval is [0,r],
and the reference geodesic has unit speed. We evaluate the kinetic term
and bound the curvature integral in the actual index form. The geometric
second variation formula for distance is a separate assertion.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Moving

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e : E} {r K : ℝ} {A : ℝ → E →L[ℝ] E}

/-- The component perpendicular to the unit tangent `e`. -/
def normal (e X : E) : E := X - ⟪e, X⟫ • e

/-- The full field in the fixed parallel frame. -/
def fullField (X Y : E) (r s : ℝ) : E := (1 - s/r) • X + (s/r) • Y

/-- The interpolation of the perpendicular components. -/
def testField (e X Y : E) (r s : ℝ) : E :=
  (1 - s/r) • normal e X + (s/r) • normal e Y

/-- The index form in the parallel frame for a unit-speed segment. -/
def indexForm (A : ℝ → E →L[ℝ] E) (V : ℝ → E) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, ‖deriv V s‖ ^ 2 - ⟪A s (V s), V s⟫

theorem fullField_endpoints (X Y : E) (hr : 0 < r) :
    fullField X Y r 0 = X ∧ fullField X Y r r = Y := by
  simp [fullField, hr.ne']

theorem testField_normal (e X Y : E) (r s : ℝ) :
    testField e X Y r s = normal e (fullField X Y r s) := by
  simp only [testField, normal, fullField, smul_sub, inner_add_right, inner_smul_right,
    add_smul, smul_smul]
  abel

theorem inner_normal (he : ‖e‖ = 1) (X : E) : ⟪e, normal e X⟫ = 0 := by
  simp only [normal, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, sub_self]

theorem normal_sq (he : ‖e‖ = 1) (X : E) : ‖normal e X‖ ^ 2 = ‖X‖ ^ 2 - ⟪e, X⟫ ^ 2 := by
  rw [normal, norm_sub_sq_real, inner_smul_right, real_inner_comm e X,
    norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem normal_le (he : ‖e‖ = 1) (X : E) : ‖normal e X‖ ≤ ‖X‖ := by
  nlinarith [normal_sq he X, norm_nonneg X, sq_nonneg ⟪e, X⟫]

theorem testField_le (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc 0 r) :
    ‖testField e X Y r s‖ ≤ ‖X‖ + ‖Y‖ := by
  have ha := div_nonneg hs.1 hr.le
  have hb := (div_le_one hr).mpr hs.2
  rw [testField_normal]
  refine (normal_le he _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (sub_nonneg.mpr hb)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ha))
    (mul_le_of_le_one_left (norm_nonneg _) hb)

theorem testField_deriv (e X Y : E) (r s : ℝ) :
    HasDerivAt (testField e X Y r) ((1 / r) • normal e (Y - X)) s := by
  have hd := (hasDerivAt_id' s).div_const r
  have h := ((hd.const_sub 1).smul_const (normal e X)).add (hd.smul_const (normal e Y))
  have hn : normal e (Y - X) = normal e Y - normal e X := by
    simp only [normal, inner_sub_right, sub_smul]
    abel
  rw [hn, smul_sub, sub_eq_add_neg, add_comm]
  rw [neg_smul] at h
  exact h

theorem testField_deriv_sq (he : ‖e‖ = 1) (X Y : E) (r s : ℝ) :
    ‖deriv (testField e X Y r) s‖ ^ 2 =
      (‖Y - X‖ ^ 2 - (⟪e, Y⟫ - ⟪e, X⟫) ^ 2) / r ^ 2 := by
  rw [(testField_deriv e X Y r s).deriv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    normal_sq he, inner_sub_right, div_pow, one_pow, div_mul_eq_mul_div, one_mul]

/-- The first term of the index form, including the radial correction. -/
theorem kinetic_integral (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, ‖deriv (testField e X Y r) s‖ ^ 2) =
      (‖Y - X‖ ^ 2 - (⟪e, Y⟫ - ⟪e, X⟫) ^ 2) / r := by
  simp_rw [testField_deriv_sq he]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp


/-- A pointwise bound for the curvature integrand without any sign restriction. -/
theorem curvature_pointwise (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r)
    (hK : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K) (s : ℝ) (hs : s ∈ Icc 0 r) :
    |⟪A s (testField e X Y r s), testField e X Y r s⟫| ≤ 2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  let V := testField e X Y r s
  have hk := (norm_nonneg (A s)).trans (hK s hs)
  have hb : ‖V‖ ≤ ‖X‖ + ‖Y‖ := testField_le he X Y hr s hs
  have hc : ‖A s V‖ ≤ K * (‖X‖ + ‖Y‖) :=
    ((A s).le_opNorm V).trans (mul_le_mul (hK s hs) hb (norm_nonneg _) hk)
  calc
    _ ≤ ‖A s V‖ * ‖V‖ := abs_real_inner_le_norm _ _
    _ ≤ K * (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) :=
      mul_le_mul hc hb (norm_nonneg _) (by positivity)
    _ = K * (‖X‖ + ‖Y‖) ^ 2 := by ring
    _ ≤ K * (2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]) hk
    _ = _ := by ring

/-- Curvature contribution on a segment of length `r`. -/
theorem curvature_integral (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r)
    (hK : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K) :
    |∫ s in (0 : ℝ)..r, ⟪A s (testField e X Y r s), testField e X Y r s⟫| ≤
      2 * K * r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  rw [← Real.norm_eq_abs]
  have hb (s : ℝ) (hs : s ∈ uIoc 0 r) :
      ‖⟪A s (testField e X Y r s), testField e X Y r s⟫‖ ≤ 2 * K * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    rw [uIoc_of_le hr.le] at hs
    rw [Real.norm_eq_abs]
    exact curvature_pointwise he X Y hr hK s (Ioc_subset_Icc_self hs)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [sub_zero, abs_of_pos hr]
  ring

/-- Two-sided estimate for the index form of the comparison field. -/
theorem index_estimate (he : ‖e‖ = 1) (X Y : E) (hr : 0 < r)
    (hA : ContinuousOn A (Icc 0 r)) (hK : ∀ s ∈ Icc (0 : ℝ) r, ‖A s‖ ≤ K) :
    |indexForm A (testField e X Y r) r -
      (‖Y - X‖ ^ 2 - (⟪e, Y⟫ - ⟪e, X⟫) ^ 2) / r| ≤
      2 * K * r * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  have hc : ContinuousOn (testField e X Y r) (Icc 0 r) :=
    HasDerivAt.continuousOn (fun s _ => testField_deriv e X Y r s)
  have hd : ContinuousOn (fun s => ‖deriv (testField e X Y r) s‖ ^ 2) (Icc 0 r) := by
    simp_rw [testField_deriv_sq he]
    exact continuousOn_const
  have hi := ((hA.clm_apply hc).inner (𝕜 := ℝ) hc).intervalIntegrable_of_Icc (μ := volume) hr.le
  rw [indexForm, intervalIntegral.integral_sub (hd.intervalIntegrable_of_Icc hr.le) hi,
    kinetic_integral he X Y hr, sub_right_comm, sub_self, zero_sub, abs_neg]
  exact curvature_integral he X Y hr hK

end MAKH.Moving
