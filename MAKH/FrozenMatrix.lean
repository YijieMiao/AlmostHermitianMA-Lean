module

public import MAKH.Ellipticity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Convex.Function

@[expose] public section

open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : ℝ}

/-- The order interval of MA L1766. Hermitian symmetry follows from the lower bound. -/
noncomputable def window (ι : Type*) [DecidableEq ι] (κ : ℝ) : Set (Matrix ι ι ℂ) :=
  Icc (κ • (1 : Matrix ι ι ℂ)) (κ⁻¹ • (1 : Matrix ι ι ℂ))

/-- A real-valued supporting functional, evaluated even outside the positive cone. -/
noncomputable def support (T A : Matrix ι ι ℂ) : ℝ :=
  Real.log T.det.re + (T⁻¹ * (A - T)).trace.re

/-- The infimum in MA L1769–1772, before composition with the real projection. -/
noncomputable def extend (κ : ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  sInf ((fun T => support T A) '' window ι κ)

theorem window_one (hκ : 0 < κ) (h₁ : κ ≤ 1) :
    (1 : Matrix ι ι ℂ) ∈ window ι κ := by
  have hp : (0 : Matrix ι ι ℂ) ≤ 1 := Matrix.PosDef.one.posSemidef.nonneg
  constructor
  · simpa only [one_smul] using smul_le_smul_of_nonneg_right h₁ hp
  · simpa only [one_smul] using smul_le_smul_of_nonneg_right ((one_le_inv₀ hκ).2 h₁) hp

omit [Fintype ι] in
private theorem window_pos (hκ : 0 < κ) {T : Matrix ι ι ℂ} (hT : T ∈ window ι κ) :
    T.PosDef := by
  simpa using (Matrix.PosDef.one.smul hκ).add_posSemidef (Matrix.le_iff.mp hT.1)

private theorem inv_scalar {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix ι ι ℂ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℂ) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_assoc, one_mul, inv_smul_smul₀ ha.ne']

/-- The actual matrix inverse lies in the same window. Its norm is the L² operator norm. -/
theorem inverse_bounds (hκ : 0 < κ) {T : Matrix ι ι ℂ} (hT : T ∈ window ι κ) :
    T.PosDef ∧ κ • (1 : Matrix ι ι ℂ) ≤ T⁻¹ ∧ T⁻¹ ≤ κ⁻¹ • (1 : Matrix ι ι ℂ) ∧ ‖T⁻¹‖ ≤ κ⁻¹ := by
  have ht := window_pos hκ hT
  have hU := CStarAlgebra.ringInverse_le_ringInverse hT.1
    (Matrix.PosDef.one.smul hκ).isStrictlyPositive
  have hL := CStarAlgebra.ringInverse_le_ringInverse hT.2 ht.isStrictlyPositive
  rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, inv_scalar hκ] at hU
  rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, inv_scalar (inv_pos.mpr hκ),
    inv_inv] at hL
  refine ⟨ht, hL, hU, ?_⟩
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_pos.mpr hκ).le ht.inv.posSemidef.nonneg,
    Algebra.algebraMap_eq_smul_one]
  exact hU

/-- Taking the real part of the trace against a positive semidefinite test matrix
preserves order, including when the two matrices do not commute. -/
theorem trace_mono {X Y H : Matrix ι ι ℂ} (h : X ≤ Y) (hH : H.PosSemidef) :
    (X * H).trace.re ≤ (Y * H).trace.re := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  have htr := (Complex.le_def.mp ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same U).trace_nonneg).1
  rw [← Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, ← hU, Matrix.trace_mul_comm,
    sub_mul, Matrix.trace_sub, Complex.sub_re, Complex.zero_re] at htr
  exact sub_nonneg.mp htr

/-- The bounds on each individual slope in MA L1784–1786. -/
theorem slope_bounds (hκ : 0 < κ) {T H : Matrix ι ι ℂ} (hT : T ∈ window ι κ)
    (hH : H.PosSemidef) :
    κ * H.trace.re ≤ (T⁻¹ * H).trace.re ∧ (T⁻¹ * H).trace.re ≤ κ⁻¹ * H.trace.re := by
  obtain ⟨_,hL,hU,_⟩ := inverse_bounds hκ hT
  simpa only [smul_mul_assoc, one_mul, trace_smul, Complex.smul_re, smul_eq_mul] using
    And.intro (trace_mono hL hH) (trace_mono hU hH)

private theorem compact_window (hκ : 0 < κ) : IsCompact (window ι κ) := by
  refine Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_Icc, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨κ⁻¹, ?_⟩
  intro T hT
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (inv_pos.mpr hκ).le
    (window_pos hκ hT).posSemidef.nonneg, Algebra.algebraMap_eq_smul_one]
  exact hT.2

private theorem support_continuous (hκ : 0 < κ) (A : Matrix ι ι ℂ) :
    ContinuousOn (fun T => support T A) (window ι κ) := by
  intro T hT
  have hp := (window_pos hκ hT).det_pos
  have hinv : ContinuousAt (fun X : Matrix ι ι ℂ => X⁻¹) T := by
    apply continuousAt_matrix_inv
    simp_rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hp.ne'
  have hdet : Continuous (fun X : Matrix ι ι ℂ => X.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have htr : Continuous (fun X : Matrix ι ι ℂ => X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact ((hdet.continuousAt.log (Complex.pos_iff.mp hp).1.ne').add
    (htr.continuousAt.comp (hinv.fun_mul (continuousAt_const.sub continuousAt_id)))).continuousWithinAt

/-- Every infimum is finite and attained, even at indefinite input matrices. -/
theorem extend_isLeast (hκ : 0 < κ) (h₁ : κ ≤ 1) (A : Matrix ι ι ℂ) :
    IsLeast ((fun T => support T A) '' window ι κ) (extend κ A) := by
  obtain ⟨T, hT, hm⟩ := (compact_window hκ).exists_isMinOn ⟨1, window_one hκ h₁⟩
    (support_continuous hκ A)
  have h : IsLeast ((fun T => support T A) '' window ι κ) (support T A) := by
    refine ⟨⟨T,hT,rfl⟩, ?_⟩
    rintro _ ⟨S,hS,rfl⟩
    exact hm hS
  unfold extend
  rw [h.csInf_eq]
  exact h

private theorem extend_le (hκ : 0 < κ) (h₁ : κ ≤ 1) (A : Matrix ι ι ℂ)
    {T : Matrix ι ι ℂ} (hT : T ∈ window ι κ) : extend κ A ≤ support T A :=
  (extend_isLeast hκ h₁ A).2 ⟨T,hT,rfl⟩

/-- The extension agrees with log det on the entire order interval. -/
theorem extend_exact (hκ : 0 < κ) (h₁ : κ ≤ 1) {A : Matrix ι ι ℂ} (hA : A ∈ window ι κ) :
    extend κ A = Real.log A.det.re := by
  apply le_antisymm
  · simpa [support] using extend_le hκ h₁ A hA
  · obtain ⟨T,hT,he⟩ := (extend_isLeast hκ h₁ A).1
    rw [← he]
    exact sub_le_iff_le_add'.mp (matrix_log_det_support (window_pos hκ hA) (window_pos hκ hT))

private theorem support_affine (T A B : Matrix ι ι ℂ) {a b : ℝ} (h : a + b = 1) :
    support T (a • A + b • B) = a * support T A + b * support T B := by
  have hT : a • A + b • B - T = a • (A - T) + b • (B - T) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
  unfold support
  rw [hT, mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul,
    Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  linarith only [congrArg (fun t => t * Real.log T.det.re) h]

theorem extend_concave (hκ : 0 < κ) (h₁ : κ ≤ 1) :
    ConcaveOn ℝ (Set.univ : Set (Matrix ι ι ℂ)) (extend κ) := by
  refine ⟨convex_univ, ?_⟩
  intro A _ B _ a b ha hb hab
  obtain ⟨T,hT,he⟩ := (extend_isLeast hκ h₁ (a • A + b • B)).1
  dsimp only at he
  rw [← he, support_affine T A B hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (extend_le hκ h₁ A hT) ha)
    (mul_le_mul_of_nonneg_left (extend_le hκ h₁ B hT) hb)

private theorem extend_diff_le (hκ : 0 < κ) (h₁ : κ ≤ 1) (A B : Matrix ι ι ℂ) {u : ℝ}
    (h : ∀ T ∈ window ι κ, (T⁻¹ * (A - B)).trace.re ≤ u) :
    extend κ A - extend κ B ≤ u := by
  obtain ⟨T,hT,he⟩ := (extend_isLeast hκ h₁ B).1
  rw [← he]
  refine (sub_le_sub (extend_le hκ h₁ A hT) le_rfl).trans ?_
  unfold support
  rw [add_sub_add_left_eq_sub, ← Complex.sub_re, ← trace_sub, ← mul_sub,
    sub_sub_sub_cancel_right]
  exact h T hT

/-- Uniform ellipticity on the whole space of Hermitian matrices. -/
theorem extend_elliptic (hκ : 0 < κ) (h₁ : κ ≤ 1) (A : Matrix ι ι ℂ) {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) :
    κ * H.trace.re ≤ extend κ (A + H) - extend κ A ∧
      extend κ (A + H) - extend κ A ≤ κ⁻¹ * H.trace.re := by
  constructor
  · rw [← neg_le_neg_iff, neg_sub]
    refine extend_diff_le hκ h₁ _ _ fun T hT => ?_
    rw [← neg_sub, add_sub_cancel_left, mul_neg, trace_neg, Complex.neg_re]
    exact neg_le_neg (slope_bounds hκ hT hH).1
  · refine extend_diff_le hκ h₁ _ _ fun T hT => ?_
    rw [add_sub_cancel_left]
    exact (slope_bounds hκ hT hH).2

private theorem trace_re_bound (A : Matrix ι ι ℂ) :
    A.trace.re ≤ Fintype.card ι * ‖A‖ := by
  have he (i : ι) : (A i i).re ≤ ‖A‖ := by
    apply (Complex.re_le_norm _).trans
    let e : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
    have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec e)
    simpa [e, EuclideanSpace.single, Matrix.mulVec_single] using h
  simpa [Matrix.trace, Complex.re_sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => he i)

/-- Globally Lipschitz dependence on the matrix input, without a positivity
hypothesis on either input. -/
theorem extend_lipschitz (hκ : 0 < κ) (h₁ : κ ≤ 1) (A B : Matrix ι ι ℂ) :
    |extend κ A - extend κ B| ≤ Fintype.card ι * κ⁻¹ * ‖A - B‖ := by
  have hd (X Y : Matrix ι ι ℂ) :
      extend κ X - extend κ Y ≤ Fintype.card ι * κ⁻¹ * ‖X - Y‖ := by
    refine extend_diff_le hκ h₁ _ _ fun T hT => (trace_re_bound _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (inverse_bounds hκ hT).2.2.2 (norm_nonneg _))) (Nat.cast_nonneg _)
  exact abs_sub_le_iff.mpr ⟨hd A B, (norm_sub_rev B A) ▸ hd B A⟩

end MAKH.Frozen
