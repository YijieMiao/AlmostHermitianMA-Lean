module

public import MAKH.Matrix

@[expose] public section

/-!
# The quadratic logarithmic determinant error

Section 3.2 of the Monge–Ampère paper. All norms on matrices in this
module are Euclidean operator norms. We prove the remainder estimate
without differentiating the complex logarithm, via the supporting
inequality for the positive Hermitian Gram matrix and its inverse.
-/

namespace MAKH

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrix_trace_re_le_card_norm (M : Matrix ι ι ℂ) :
    M.trace.re ≤ Fintype.card ι * ‖M‖ := by
  have he (i : ι) : (M i i).re ≤ ‖M‖ := by
    apply (Complex.re_le_norm _).trans
    let e : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
    have h := (PiLp.norm_apply_le _ i).trans (M.l2_opNorm_mulVec e)
    simpa [e, EuclideanSpace.single, Matrix.mulVec_single] using h
  simpa [Matrix.trace, Complex.re_sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ he i)

private theorem matrix_log_det_upper {M : Matrix ι ι ℂ} (hu : IsUnit (1 + M)) :
    2 * Real.log ‖(1 + M).det‖ ≤ 2 * M.trace.re + Fintype.card ι * ‖M‖ ^ 2 := by
  have hI : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  have h := matrix_log_det_support
    ((Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mpr hI) hI
  have hid : star (1 + M) * 1 * (1 + M) - 1 = M + star M + star M * M := by
    rw [star_add, star_one, mul_one, add_mul, one_mul, mul_add, mul_one,
      add_assoc 1 M, add_sub_cancel_left, add_assoc]
  rw [matrix_log_det_congruence hI hu, Matrix.det_one, Complex.one_re, Real.log_one,
    zero_add, sub_zero, hid, Matrix.inv_eq_left_inv (one_mul _), one_mul, trace_add,
    trace_add, Complex.add_re, Complex.add_re, star_eq_conjTranspose, trace_conjTranspose] at h
  have ht := matrix_trace_re_le_card_norm (Mᴴ * M)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at ht
  have hstar : (star M.trace).re = M.trace.re := rfl
  rw [hstar] at h
  linarith only [h, ht]

/-- The quadratic logarithmic determinant error from Section 3.2, lines 1462–1467.
The upper estimate is the tangent inequality at the identity for the Gram
matrix. Applying the same estimate to the inverse gives the lower estimate. -/
theorem matrix_log_det_remainder {V : Matrix ι ι ℂ} (hV : ‖V‖ ≤ 1 / 2) :
    |Real.log ‖(1 + V).det‖ - V.trace.re| ≤ 4 * Fintype.card ι * ‖V‖ ^ 2 := by
  have hu : IsUnit (1 + V) := by
    simpa using isUnit_one_sub_of_norm_lt_one (x := -V) (by rw [norm_neg]; linarith only [hV])
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  refine ⟨?_, by linarith only [matrix_log_det_upper hu, mul_nonneg hn (sq_nonneg ‖V‖)]⟩
  obtain ⟨U, hU⟩ := hu
  let W : Matrix ι ι ℂ := ↑(U⁻¹) - 1
  have hi : 1 + W = (↑(U⁻¹) : Matrix ι ι ℂ) := by simp [W]
  have hw : IsUnit (1 + W) := hi.symm ▸ (Units.isUnit U⁻¹)
  have hp : (1 + W) * (1 + V) = 1 := by rw [hi, ← hU, U.inv_mul]
  have hsum : W + V = -(W * V) := by
    rw [add_mul, one_mul, mul_add, mul_one, add_assoc, ← add_assoc V,
      add_eq_left, add_comm V] at hp
    exact eq_neg_of_add_eq_zero_left hp
  have ht : ‖W + V‖ ≤ ‖W‖ * ‖V‖ := by
    rw [hsum, norm_neg]
    exact norm_mul_le W V
  have hW : ‖W‖ ≤ 2 * ‖V‖ := by
    have h := norm_sub_le (W + V) V
    rw [add_sub_cancel_right] at h
    linarith only [ht, h, mul_le_mul_of_nonneg_left hV (norm_nonneg W)]
  have htr := (matrix_trace_re_le_card_norm (W + V)).trans
    (mul_le_mul_of_nonneg_left (ht.trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg V))) hn)
  rw [Matrix.trace_add, Complex.add_re] at htr
  have hd := congrArg (fun A : Matrix ι ι ℂ ↦ Real.log ‖A.det‖) hp
  have hv₁ := ((Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit (1 + V) by
    rw [← hU]; exact U.isUnit)).ne_zero
  have hw₁ := ((Matrix.isUnit_iff_isUnit_det _).mp hw).ne_zero
  rw [Matrix.det_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hw₁)
    (norm_ne_zero_iff.mpr hv₁), Matrix.det_one, norm_one, Real.log_one] at hd
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg W) hW 2) hn
  linarith only [matrix_log_det_upper hw, htr, hd, hsq]

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- The mean-zero assumption cancels the full linear trace term after integration.
The probability measure can be the manuscript's normalized interval measure. -/
theorem matrix_log_det_average_remainder {V : α → Matrix ι ι ℂ} {r : ℝ}
    (hc : Continuous V) (hmean : (∫ x, V x ∂μ) = 0)
    (hV : ∀ x, ‖V x‖ ≤ r) (hr : r ≤ 1 / 2) :
    |∫ x, Real.log ‖(1 + V x).det‖ ∂μ| ≤ 4 * Fintype.card ι * r ^ 2 := by
  let L := Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℝ ℂ))
  have hsmall (x : α) : ‖V x‖ ≤ 1 / 2 := (hV x).trans hr
  have hu (x : α) : IsUnit (1 + V x) := by
    simpa using isUnit_one_sub_of_norm_lt_one (x := -V x) (by
      rw [norm_neg]; linarith only [hsmall x])
  have hl : Continuous (fun x ↦ Real.log ‖(1 + V x).det‖) :=
    (continuous_const.add hc).matrix_det.norm.log fun x ↦ norm_ne_zero_iff.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu x)).ne_zero
  have hi : Integrable V μ := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : ∀ᵐ x ∂μ, ‖Real.log ‖(1 + V x).det‖ - L (V x)‖ ≤ 4 * Fintype.card ι * r ^ 2 := by
    refine ae_of_all μ fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact (matrix_log_det_remainder (hsmall x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV x) 2)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hbound := norm_integral_le_of_norm_le_const h
  rw [integral_sub (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
    (L.integrable_comp hi), L.integral_comp_comm hi, hmean, map_zero, sub_zero,
    Real.norm_eq_abs, probReal_univ, mul_one] at hbound
  exact hbound

/-- Quantitative matrix part of Lemma 3.3. Here `B` represents `A_x`,
`c = 1 + λD`, `r` bounds `‖V_z‖` and `ω` controls the variation of
the logarithmic right-hand side along each displacement. -/
theorem matrix_pullback_det_deficit {A U V : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    {r c ω : ℝ} (hB : B.PosDef) (hc : 0 < c)
    (hA : ∀ x, (A x).PosDef) (hU : ∀ x, star (U x) * U x = 1)
    (cA : Continuous A) (cU : Continuous U) (cV : Continuous V)
    (hmean : (∫ x, V x ∂μ) = 0) (hV : ∀ x, ‖V x‖ ≤ r) (hr : r ≤ 1 / 2)
    (hmod : ∀ x, Real.log B.det.re - Real.log (A x).det.re ≤ ω) :
    let T := fun x ↦ U x * (1 + V x)
    let N := ∫ x, star (T x) * A x * T x ∂μ
    N.PosDef ∧ Real.log ((c • B).det.re / N.det.re) ≤
      Fintype.card ι * (c - 1) + ω + 8 * Fintype.card ι * r ^ 2 := by
  intro T N
  have hs (x : α) : ‖V x‖ < 1 := (hV x).trans_lt (by linarith only [hr])
  have ht (x : α) : IsUnit (T x) := by
    have hu : IsUnit (U x) :=
      isUnit_of_mul_isUnit_right (show IsUnit (star (U x) * U x) by rw [hU x]; exact isUnit_one)
    have hv : IsUnit (1 + V x) := by
      simpa using isUnit_one_sub_of_norm_lt_one (x := -V x) (by simpa using hs x)
    exact hu.mul hv
  have cT : Continuous T := cU.mul (continuous_const.add cV)
  have cP : Continuous (fun x ↦ star (T x) * A x * T x) := (cT.star.mul cA).mul cT
  have hN : N.PosDef := matrix_average_posDef
    (ae_of_all μ fun x ↦ (Matrix.IsUnit.posDef_star_left_conjugate_iff (ht x)).mpr (hA x))
    (cP.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine ⟨hN, ?_⟩
  have hl : Continuous (fun x ↦ Real.log (A x).det.re) :=
    (Complex.continuous_re.comp cA.matrix_det).log
      (fun x ↦ (Complex.pos_iff.mp (hA x).det_pos).1.ne')
  have hm : (∫ _ : α, Real.log B.det.re - ω ∂μ) ≤ (∫ x, Real.log (A x).det.re ∂μ) :=
    integral_mono (integrable_const _) (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x ↦ by dsimp; linarith only [hmod x])
  rw [integral_const, probReal_univ, one_smul] at hm
  have hj : (∫ x, Real.log (A x).det.re ∂μ) +
      2 * (∫ x, Real.log ‖(1 + V x).det‖ ∂μ) ≤ Real.log N.det.re :=
    matrix_log_det_pullback_average μ hA hU hs cA cU cV
  have he := (abs_le.mp (matrix_log_det_average_remainder cV hmean hV hr)).1
  have hc' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  rw [Real.log_div (Complex.pos_iff.mp (hB.smul hc).det_pos).1.ne'
    (Complex.pos_iff.mp hN.det_pos).1.ne', matrix_log_det_smul hB hc]
  linarith only [hm, hj, he, hc']

end MAKH
