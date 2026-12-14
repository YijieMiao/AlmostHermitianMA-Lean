module

public import MAKH.StrongChart
public import MAKH.IntrinsicDensity
public import MAKH.Matrix

@[expose] public section

namespace MAKH.Strong

open MAKH.Intrinsic Matrix Module Chart
open scoped RealInnerProductSpace ComplexOrder MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

/-- Equal volumes give a subsolution by the supporting plane to log det,
taken at the second form. Only the second metric will enter the bounds. -/
theorem density_frame (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    (he : realWedge A ha ^ n = realWedge B hs ^ n) :
    ∃ (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E),
      (∀ X Y, B (T X) (j (T Y)) = ⟪X,Y⟫) ∧
      (∀ i, T (e (.inr i)) = j (T (e (.inl i)))) ∧
      0 ≤ ∑ i : Fin n, (A (T (e (.inl i))) (j (T (e (.inl i)))) -
        B (T (e (.inl i))) (j (T (e (.inl i))))) := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj B hs htB hpB
  have ho := frameJ_orthogonal j hjj B hs T hT
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  refine ⟨T, e, hT, fun i ↦ by rw [hb, frameJ_apply], ?_⟩
  have hdet := (realWedge_equation j hjj A ha ht T e hb hp B hs htB hpB 1).mp
    (by rw [one_smul, he])
  rw [Complex.ofReal_one, one_mul] at hdet
  have hunit : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htB T hT, fundamental_matrix _ ho e hb]
  have h := matrix_log_det_support (frameMatrix_posDef j hjj A ha ht T e hb hp)
    (frameMatrix_posDef j hjj B hs htB T e hb hpB)
  rw [hdet, sub_self, hunit, inv_one, one_mul, ← hunit, trace, Complex.re_sum] at h
  simp only [diag_apply, Matrix.sub_apply, Complex.sub_re, frameMatrix, formMatrix, of_apply,
    formPair, pullForm_apply, frameJ_apply] at h
  exact h

theorem frame_rank (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    {K : ℝ} (hK : 0 < K) (h : ∀ v, ‖T.symm v‖ ^ 2 ≤ K * ‖v‖ ^ 2) (v : E) :
    K⁻¹ * ‖v‖ ^ 2 ≤ ∑ i, ⟪v,T (e i)⟫ ^ 2 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let w := ContinuousLinearMap.adjoint T.toContinuousLinearMap v
  have hinner (x : E) : ⟪w,x⟫ = ⟪v,T x⟫ :=
    ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap x v
  have hs := e.sum_sq_norm_inner_left w
  simp only [Real.norm_eq_abs, sq_abs, hinner] at hs
  rw [hs, inv_mul_le_iff₀ hK]
  by_cases hv : v = 0
  · rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have he := abs_real_inner_le_norm w (T.symm v)
  rw [hinner, T.apply_symm_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at he
  have hpow := pow_le_pow_left₀ (sq_nonneg _) he 2
  rw [mul_pow] at hpow
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hv) 2)
  linarith only [hpow, mul_le_mul_of_nonneg_left (h v) (sq_nonneg ‖w‖)]

omit [FiniteDimensional ℝ E] in
theorem drift_bound {J : E → E →L[ℝ] E} {z : E} {D : ℝ}
    (hd : ‖fderiv ℝ J z‖ ≤ D) (X : E) :
    ‖drift 0 J z X‖ ≤ D * (‖X‖ ^ 2 + ‖J z X‖ ^ 2) := by
  have hD : 0 ≤ D := (norm_nonneg (fderiv ℝ J z)).trans hd
  have h (v w : E) : ‖fderiv ℝ J z v w‖ ≤ D * ‖v‖ * ‖w‖ :=
    ((fderiv ℝ J z v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ J z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _))
  simp [drift, covJ]
  exact (norm_sub_le _ _).trans (by
    linarith only [h (J z X) X, h X (J z X), mul_nonneg hD (sq_nonneg (‖X‖ - ‖J z X‖))])

/-- The local elliptic inequality from actual equal top powers, without
assuming a linearized equation or any pre-existing matrix representation. -/
theorem density_subsolution (hd : finrank ℝ E = 2*n)
    {J : E → E →L[ℝ] E} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hJ : DifferentiableAt ℝ J z) (hjj : ∀ X, J z (J z X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J z X) (J z Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (J z X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (J z X) (J z Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (J z X))
    (he : realWedge A ha ^ n = realWedge B hs ^ n)
    (hdiff : ∀ X, A X (J z X) - B X (J z X) = complexHessian J u z X (J z X))
    {k K D : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hl : ∀ X, k * ‖X‖ ^ 2 ≤ B X (J z X))
    (hr : ∀ X, B X (J z X) ≤ K * ‖X‖ ^ 2)
    (hD : ‖fderiv ℝ J z‖ ≤ D) :
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z := by
  obtain ⟨T,e,hT,hej,hts⟩ := density_frame hd (J z) hjj A B ha ht hp hs htB hpB he
  let X (i : Fin n) := T (e (.inl i))
  have hup (i : Fin n ⊕ Fin n) : ‖T (e i)‖ ^ 2 ≤ k⁻¹ := by
    have h := hl (T (e i))
    rw [hT, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow] at h
    rwa [← one_div, le_div_iff₀ hk, mul_comm]
  have hlo (v : E) : ‖T.symm v‖ ^ 2 ≤ K*‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hT, T.apply_symm_apply]
    exact hr v
  refine SubsolutionAt.of_directions (fun i ↦ T (e i)) (∑ i, drift 0 J z (X i))
    (frame_rank T e hK hlo) ?_ ?_ ?_
  · have h := Finset.sum_le_card_nsmul Finset.univ _ k⁻¹ (fun i _ ↦ hup i)
    simpa only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, two_mul] using h
  · refine (norm_sum_le _ _).trans ?_
    have h (i : Fin n) : ‖drift 0 J z (X i)‖ ≤ D*(k⁻¹+k⁻¹) := by
      refine (drift_bound hD _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (hup (.inl i)) ?_) ((norm_nonneg (fderiv ℝ J z)).trans hD))
      rw [show J z (X i) = T (e (.inr i)) from (hej i).symm]
      exact hup _
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ h i)
  · simp_rw [hdiff] at hts
    have ht' := trace_projection (Γ := 0) (fun _ _ ↦ rfl) hjj hu hJ X
    simp only [realHessian, zero_apply, map_zero, sub_zero, map_smul,
      smul_eq_mul, Finset.sum_add_distrib, X] at ht'
    rw [Fintype.sum_sum_type]
    simp_rw [hej]
    linarith only [hts, ht']

end MAKH.Strong
