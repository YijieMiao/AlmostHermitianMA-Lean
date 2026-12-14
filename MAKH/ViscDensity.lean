module

public import MAKH.StrongDensity

@[expose] public section

/-!
# Semipositive test forms in the density comparison

An exterior equation can be read off before positive definiteness is known.
A nonnegative Hermitian test matrix whose determinant dominates that of
a positive reference matrix is automatically positive definite. The
supporting-plane estimate then uses only the reference metric in its
ellipticity constants.
-/

namespace MAKH.Strong

open MAKH.Intrinsic Matrix Module Chart
open scoped RealInnerProductSpace ComplexOrder MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

theorem realWedge_power_ne_zero (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X) (B : Tensor E)
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    realWedge B hs ^ n ≠ 0 := by
  intro hz
  obtain ⟨_, _, _, hp, hdet, _⟩ := matrix_of_density j hjj B hs htB hd hpB
    B hs htB hpB 0 (by rw [zero_smul, hz])
  exact (Complex.pos_iff.mp hp.det_pos).1.ne' hdet

private theorem hermitian_det_im {A : Matrix (Fin n) (Fin n) ℂ} (h : A.IsHermitian) :
    A.det.im = 0 := by
  have hstar : star A.det = A.det := by rw [← det_conjTranspose, h.eq]
  have hi := congrArg Complex.im hstar
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith only [hi]

section Frame

variable (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
  (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
  (ht : ∀ X Y, A (j X) (j Y) = A X Y)
  (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
  (hb : ∀ i, e (.inr i) = frameJ T j (e (.inl i)))

include hjj ht hb in
/-- Determinant equivalence for arbitrary real skew forms of type (1,1). -/
theorem visc_realWedge_equation (B : Tensor E) (hs : ∀ X Y, B X Y = -B Y X)
    (htB : ∀ X Y, B (j X) (j Y) = B X Y) (c : ℝ) :
    realWedge A ha ^ n = c • realWedge B hs ^ n ↔
      (frameMatrix j A T e).det = (c : ℂ) * (frameMatrix j B T e).det := by
  have hA := frameMatrix_hermitian j hjj A ha ht T e
  have hB := frameMatrix_hermitian j hjj B hs htB T e
  rw [realWedge_frame j hjj A ha ht T e hb, realWedge_frame j hjj B hs htB T e hb,
    smul_pow, smul_pow, smul_comm c, ← sub_eq_zero, ← smul_sub, smul_eq_zero,
    or_iff_right (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0)), sub_eq_zero,
    hermitianForm_pow hA, hermitianForm_pow hB, smul_smul,
    ← sub_eq_zero, ← sub_smul, smul_eq_zero,
    or_iff_left (frameForm_unit_pow_ne_zero (frameD_surjective T e)), sub_eq_zero,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hermitian_det_im hA, hermitian_det_im hB]
  simp

include hjj ha ht hb in
omit [FiniteDimensional ℝ E] in
theorem visc_frameMatrix_posSemidef_iff :
    (frameMatrix j A T e).PosSemidef ↔ ∀ X, 0 ≤ A X (j X) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hp⟩ X
    have h := hp (coordinates e (T.symm X))
    rw [frameMatrix_eval j hjj A ht T e hb, T.apply_symm_apply] at h
    exact (Complex.nonneg_iff.mp h).1
  · intro hp
    refine ⟨frameMatrix_hermitian j hjj A ha ht T e, ?_⟩
    intro z
    obtain ⟨X, rfl⟩ := coordinates_surjective e z
    rw [frameMatrix_eval j hjj A ht T e hb, Complex.nonneg_iff]
    exact ⟨hp (T X), show 0 = A (T X) (T X) from by linarith only [ha (T X) (T X)]⟩

end Frame

theorem visc_density_frame (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, 0 ≤ A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    (he : ∃ t : ℝ, 1 ≤ t ∧ realWedge A ha ^ n = t • realWedge B hs ^ n) :
    ∃ (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E),
      (∀ X Y, B (T X) (j (T Y)) = ⟪X,Y⟫) ∧
      (∀ i, T (e (.inr i)) = j (T (e (.inl i)))) ∧
      0 ≤ ∑ i : Fin n, (A (T (e (.inl i))) (j (T (e (.inl i)))) -
        B (T (e (.inl i))) (j (T (e (.inl i))))) := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj B hs htB hpB
  have ho := frameJ_orthogonal j hjj B hs T hT
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq j hjj T) ho hd
  refine ⟨T, e, hT, fun i ↦ by rw [hb, frameJ_apply], ?_⟩
  obtain ⟨t, ht1, he⟩ := he
  have hdet := (visc_realWedge_equation j hjj A ha ht T e hb B hs htB t).mp he
  have hunit : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htB T hT, fundamental_matrix _ ho e hb]
  rw [hunit, det_one, mul_one] at hdet
  have hne : (frameMatrix j A T e).det ≠ 0 := by
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht1).ne'
  have hpos := ((visc_frameMatrix_posSemidef_iff j hjj A ha ht T e hb).mpr hp)
    |>.posDef_iff_det_ne_zero.mpr hne
  have h := matrix_log_det_support hpos (frameMatrix_posDef j hjj B hs htB T e hb hpB)
  rw [hdet, Complex.ofReal_re, hunit, det_one, Complex.one_re, Real.log_one, sub_zero,
    inv_one, one_mul, ← hunit, trace, Complex.re_sum] at h
  have htrace := (Real.log_nonneg ht1).trans h
  simp only [diag_apply, Matrix.sub_apply, Complex.sub_re, frameMatrix, formMatrix, of_apply,
    formPair, pullForm_apply, frameJ_apply] at htrace
  exact htrace

private theorem visc_frame_rank (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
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
private theorem visc_drift_bound {J : E → E →L[ℝ] E} {z : E} {D : ℝ}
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

/-- The local elliptic inequality from a lower bound on top powers, without
assuming a linearized equation or any pre-existing matrix representation. -/
theorem visc_density_subsolution (hd : finrank ℝ E = 2*n)
    {J : E → E →L[ℝ] E} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hJ : DifferentiableAt ℝ J z) (hjj : ∀ X, J z (J z X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J z X) (J z Y) = A X Y)
    (hp : ∀ X, 0 ≤ A X (J z X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (J z X) (J z Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (J z X))
    (he : ∃ t : ℝ, 1 ≤ t ∧ realWedge A ha ^ n = t • realWedge B hs ^ n)
    (hdiff : ∀ X, A X (J z X) - B X (J z X) = complexHessian J u z X (J z X))
    {k K D : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hl : ∀ X, k * ‖X‖ ^ 2 ≤ B X (J z X))
    (hr : ∀ X, B X (J z X) ≤ K * ‖X‖ ^ 2)
    (hD : ‖fderiv ℝ J z‖ ≤ D) :
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z := by
  obtain ⟨T,e,hT,hej,hts⟩ := visc_density_frame hd (J z) hjj A B ha ht hp hs htB hpB he
  let X (i : Fin n) := T (e (.inl i))
  have hup (i : Fin n ⊕ Fin n) : ‖T (e i)‖ ^ 2 ≤ k⁻¹ := by
    have h := hl (T (e i))
    rw [hT, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow] at h
    rwa [← one_div, le_div_iff₀ hk, mul_comm]
  have hlo (v : E) : ‖T.symm v‖ ^ 2 ≤ K*‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hT, T.apply_symm_apply]
    exact hr v
  refine SubsolutionAt.of_directions (fun i ↦ T (e i)) (∑ i, drift 0 J z (X i))
    (visc_frame_rank T e hK hlo) ?_ ?_ ?_
  · have h := Finset.sum_le_card_nsmul Finset.univ _ k⁻¹ (fun i _ ↦ hup i)
    simpa only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, two_mul] using h
  · refine (norm_sum_le _ _).trans ?_
    have h (i : Fin n) : ‖drift 0 J z (X i)‖ ≤ D*(k⁻¹+k⁻¹) := by
      refine (visc_drift_bound hD _).trans (mul_le_mul_of_nonneg_left (add_le_add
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
