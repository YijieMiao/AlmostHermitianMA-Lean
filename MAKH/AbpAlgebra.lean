module

public import MAKH.IntrinsicDensity
public import MAKH.LogLine
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Real determinant in the coordinates of the contact set (MA §2.2)

The chart metric need not be the fixed real inner product. The determinant
of the positive coordinate operator is the square of the density ratio
times the determinant of the reference operator. The midpoint comparison
uses only J² = -I and thus works directly in the original chart.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.Intrinsic Module Matrix
open scoped RealInnerProductSpace MatrixOrder ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Real endomorphism representing (X,Y) ↦ A(X,JY), with respect to
the fixed real coordinate inner product. -/
def formOp (j : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.flip.comp j)

theorem formOp_inner (j : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) (Y X : E) :
    ⟪formOp j A Y, X⟫ = A X (j Y) :=
  InnerProductSpace.toDual_symm_apply

theorem formOp_symm (j : E →L[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) : (formOp j A).toLinearMap.IsSymmetric := by
  intro X Y
  change ⟪formOp j A X,Y⟫ = ⟪X,formOp j A Y⟫
  rw [real_inner_comm _ X, formOp_inner, formOp_inner, ha Y, form_J_left j hj A ht, neg_neg]

omit [FiniteDimensional ℝ E] in
private def coordEquiv (T : E ≃L[ℝ] E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    E ≃ₗ[ℝ] (Fin n → ℂ) := by
  let L := LinearMap.pi (complexFrame (frameDx T b) (frameDy T b))
  have he (X : E) : L X = coordinates b (T.symm X) := complexFrame_coordinates b (T.symm X)
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro X Y h
    rw [he, he] at h
    exact T.symm.injective (coordinates_injective b h)
  · intro z
    obtain ⟨X,rfl⟩ := coordinates_surjective b z
    exact ⟨T X, by rw [he, T.symm_apply_apply]⟩

private theorem frame_eval_real (j : E →L[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (T : E ≃L[ℝ] E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = frameJ T j (b (.inl i))) (X Y : E) :
    (star (coordEquiv T b X) ⬝ᵥ frameMatrix j A T b *ᵥ coordEquiv T b Y).re =
      ⟪formOp j A Y,X⟫ := by
  have he (Z : E) : coordEquiv T b Z = coordinates b (T.symm Z) :=
    complexFrame_coordinates b (T.symm Z)
  rw [he, he, frameMatrix_eval j hj A ht T b hb, T.apply_symm_apply,
    T.apply_symm_apply, formOp_inner]

/-- Equality of exterior powers determines the determinant in the real
coordinates, including the change from the reference metric. -/
theorem formOp_det (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hj : ∀ X, j (j X) = -X) (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    {c : ℝ} (he : realWedge A ha ^ n = c • realWedge B hs ^ n) :
    (formOp j A).det = (formOp j B).det * c ^ 2 := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hj B hs htB hpB
  have ho := frameJ_orthogonal j hj B hs T hT
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq j hj T) ho hd
  have hI : frameMatrix j B T e = 1 := by
    rw [frameMatrix, pull_metric j B htB T hT, fundamental_matrix _ ho e hb]
  have hdet := (realWedge_equation j hj A ha ht T e hb hp B hs htB hpB c).mp he
  rw [hI, det_one, mul_one] at hdet
  let L := coordEquiv T e
  let P := (frameMatrix j A T e).toLin'.restrictScalars ℝ
  let R := L.symm.toLinearMap ∘ₗ P ∘ₗ L.toLinearMap
  have hR (Y : E) : L (R Y) = frameMatrix j A T e *ᵥ L Y := by
    change L (L.symm (P (L Y))) = _
    rw [L.apply_symm_apply]
    rfl
  have heq : (formOp j A).toLinearMap = (formOp j B).toLinearMap ∘ₗ R := by
    ext Y
    apply ext_inner_right ℝ
    intro X
    change ⟪formOp j A Y,X⟫ = ⟪formOp j B (R Y),X⟫
    rw [← frame_eval_real j hj A ht T e hb, ← frame_eval_real j hj B htB T e hb, hI, one_mulVec]
    exact congrArg (fun z ↦ (star (L X) ⬝ᵥ z).re) (hR Y).symm
  change LinearMap.det (formOp j A).toLinearMap =
    LinearMap.det (formOp j B).toLinearMap * c ^ 2
  rw [heq, LinearMap.det_comp]
  congr 1
  change LinearMap.det (L.symm.toLinearMap ∘ₗ P ∘ₗ L.symm.symm.toLinearMap) = _
  rw [LinearMap.det_conj P L.symm]
  unfold P
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', hdet, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]


theorem positive_det {S : E →ₗ[ℝ] E} (hs : S.IsPositive) : 0 ≤ S.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis]
  exact ((LinearMap.posSemidef_toMatrix_iff b).mpr hs).det_nonneg

theorem positive_det_mono {S A : E →ₗ[ℝ] E} (hs : S.IsPositive)
    (h : (A-S).IsPositive) : S.det ≤ A.det := by
  let b := stdOrthonormalBasis ℝ E
  by_cases hzero : S.det = 0
  · rw [hzero]
    exact positive_det (by simpa using h.add hs)
  rw [← LinearMap.det_toMatrix b.toBasis] at hzero ⊢
  rw [← LinearMap.det_toMatrix b.toBasis A]
  have hpos := ((LinearMap.posSemidef_toMatrix_iff b).mpr hs).posDef_iff_det_ne_zero.mpr hzero
  have hle := (LinearMap.posSemidef_toMatrix_iff b).mpr h
  rw [map_sub] at hle
  obtain ⟨_,_,hle'⟩ := log_line_relative_spectrum hpos (Matrix.le_iff.mpr hle)
  exact hle'

/-- A singular contact Hessian has zero determinant. In the other case
the log determinant is concave along the real segment. -/
theorem det_midpoint {S U : E →ₗ[ℝ] E} (hs : S.IsPositive)
    (hu : U.IsPositive) (he : U.det = S.det) :
    S.det ≤ LinearMap.det ((1/2 : ℝ) • (S+U)) := by
  by_cases hz : S.det = 0
  · rw [hz]
    exact positive_det ((hs.add hu).smul_of_nonneg (by norm_num))
  let b := stdOrthonormalBasis ℝ E
  have hu' : U.det ≠ 0 := he.symm ▸ hz
  rw [← LinearMap.det_toMatrix b.toBasis] at hz hu' ⊢
  rw [← LinearMap.det_toMatrix b.toBasis U, ← LinearMap.det_toMatrix b.toBasis S] at he
  rw [← LinearMap.det_toMatrix b.toBasis ((1/2 : ℝ) • (S+U)), map_smul, map_add]
  have hp := ((LinearMap.posSemidef_toMatrix_iff b).mpr hs).posDef_iff_det_ne_zero.mpr hz
  have hq := ((LinearMap.posSemidef_toMatrix_iff b).mpr hu).posDef_iff_det_ne_zero.mpr hu'
  have h := (log_line_concave (ι := Fin (finrank ℝ E)) (𝕜 := ℝ)).2 hp hq
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [RCLike.re_to_real, smul_eq_mul, he, ← smul_add] at h
  have hm := (hp.add_posSemidef hq.posSemidef).smul (show (0 : ℝ) < 1/2 by norm_num)
  apply (Real.log_le_log_iff hp.det_pos hm.det_pos).mp
  linarith only [h]

/-- The unit-circle determinant condition on J is valid even in a
non-orthonormal coordinate chart. -/
theorem det_conjugate (S j : E →ₗ[ℝ] E) (hj : ∀ X, j (j X) = -X) :
    LinearMap.det (j.adjoint ∘ₗ S ∘ₗ j) = S.det := by
  have hj4 : (j ∘ₗ j) ∘ₗ (j ∘ₗ j) = LinearMap.id := by
    ext X
    simp only [LinearMap.comp_apply, hj, neg_neg, LinearMap.id_apply]
  have hd := congrArg LinearMap.det hj4
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at hd
  have hsq : j.det * j.det = 1 := by
    apply (sq_eq_sq₀ (mul_self_nonneg _) zero_le_one).mp
    rw [sq, hd, one_pow]
  let b := stdOrthonormalBasis ℝ E
  have ha : j.adjoint.det = j.det := by
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
  rw [LinearMap.det_comp, LinearMap.det_comp, ha, mul_comm S.det, ← mul_assoc, hsq, one_mul]

/-- The sharp determinant bound of the paper, in the original coordinates. -/
theorem det_le_of_projected_le {S A : E →ₗ[ℝ] E} (hs : S.IsPositive)
    (ha : A.IsSymmetric) (j : E →ₗ[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (hle : ∀ X, (⟪S X,X⟫ + ⟪S (j X),j X⟫) / 2 ≤ ⟪A X,X⟫) : |S.det| ≤ A.det := by
  have hu := hs.adjoint_conj j
  have hp := (hs.add hu).smul_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [abs_of_nonneg (positive_det hs)]
  refine (det_midpoint hs hu (det_conjugate S j hj)).trans (positive_det_mono hp ?_)
  refine (LinearMap.isPositive_iff _).mpr ⟨ha.sub hp.isSymmetric, fun X ↦ ?_⟩
  rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, real_inner_smul_left,
    LinearMap.add_apply, inner_add_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.comp_apply]
  linarith only [hle X]

end MAKH.Abp
