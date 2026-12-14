module

public import MAKH.IntrinsicMetric
public import MAKH.WedgeInjective

@[expose] public section

/-!
# The coordinate-free equation and normalized pointwise matrix

The input is an equality of actual top forms on the original chart vector
space. Both the metric normalization T and the adapted basis are constructed.
No equation in a chosen matrix representation is assumed.
-/

noncomputable section

namespace MAKH.Intrinsic

open Matrix Module
open scoped RealInnerProductSpace ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
  (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X)
  (ht : ∀ X Y, A (j X) (j Y) = A X Y)
  (T : E ≃L[ℝ] E) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
  (hb : ∀ i, b (.inr i) = frameJ T j (b (.inl i)))

/-- Standard exterior realization, with no choice of basis in the definition. -/
def realWedge [FiniteDimensional ℝ E] (A : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) : ExteriorAlgebra ℝ (Dual ℝ E) :=
  asRealWedge A.toLinearMap₁₂ ha

def frameMatrix : Matrix (Fin n) (Fin n) ℂ :=
  formMatrix (frameJ T j) (pullForm T A) b

include hjj ha ht in
theorem frameMatrix_hermitian : (frameMatrix j A T b).IsHermitian :=
  formMatrix_hermitian _ (frameJ_sq j hjj T) _ (pull_skew A ha T) (pull_type j A ht T) b

include hjj ha ht hb in
theorem frameMatrix_posDef (hp : ∀ X, X ≠ 0 → 0 < A X (j X)) :
    (frameMatrix j A T b).PosDef :=
  (formMatrix_posDef_iff _ (frameJ_sq j hjj T) _ (pull_skew A ha T) (pull_type j A ht T)
    b hb).mpr (pull_positive j A hp T)

include hjj ht hb in
theorem frameMatrix_eval (X Y : E) :
    star (coordinates b X) ⬝ᵥ frameMatrix j A T b *ᵥ coordinates b Y =
      (⟨A (T X) (j (T Y)), A (T X) (T Y)⟩ : ℂ) := by
  rw [frameMatrix, formMatrix_eval _ (frameJ_sq j hjj T) _ (pull_type j A ht T) b hb,
    pullForm_apply, pullForm_apply, frameJ_apply]

def frameDx (i : Fin n) := (dx b i).comp T.symm.toLinearEquiv.toLinearMap
def frameDy (i : Fin n) := (dy b i).comp T.symm.toLinearEquiv.toLinearMap

theorem frameD_surjective :
    Function.Surjective (fun X ↦ fun i ↦ (frameDx T b i X, frameDy T b i X)) := by
  intro w
  obtain ⟨X, hX⟩ := coframe_surjective b w
  refine ⟨T X, ?_⟩
  change (fun i ↦ (dx b i (T.symm (T X)), dy b i (T.symm (T X)))) = w
  rwa [T.symm_apply_apply]

include hjj ht hb in
theorem realWedge_frame [FiniteDimensional ℝ E] :
    realWedge A ha = (1/2 : ℝ) • hermitianForm (frameMatrix j A T b)
      (complexFrame (frameDx T b) (frameDy T b)) := by
  apply asRealWedge_hermitian _ ha (frameMatrix_hermitian j hjj A ha ht T b)
  intro X Y
  have he (Z : E) :
      (fun i ↦ complexFrame (frameDx T b) (frameDy T b) i Z) = coordinates b (T.symm Z) :=
    complexFrame_coordinates b (T.symm Z)
  rw [he, he, frameMatrix_eval j hjj A ht T b hb, T.apply_symm_apply, T.apply_symm_apply]
  rfl

include hjj ht hb in
theorem realWedge_equation [FiniteDimensional ℝ E] (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, B X Y = -B Y X)
    (htB : ∀ X Y, B (j X) (j Y) = B X Y) (hpB : ∀ X, X ≠ 0 → 0 < B X (j X)) (c : ℝ) :
    realWedge A ha ^ n = c • realWedge B hs ^ n ↔
      (frameMatrix j A T b).det = (c : ℂ) * (frameMatrix j B T b).det := by
  rw [realWedge_frame j hjj A ha ht T b hb, realWedge_frame j hjj B hs htB T b hb,
    smul_pow, smul_pow, smul_comm c, ← sub_eq_zero, ← smul_sub, smul_eq_zero,
    or_iff_right (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0)), sub_eq_zero]
  exact hermitianForm_equation (frameMatrix_posDef j hjj A ha ht T b hb hp)
    (frameMatrix_posDef j hjj B hs htB T b hb hpB) (frameD_surjective T b) c

include hjj ht in
/-- Matrix representation and determinant from a top-degree identity, even
when the background metric differs from the ambient coordinate metric. -/
theorem matrix_of_density [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * n)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (ω : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, ω X Y = -ω Y X)
    (hω : ∀ X Y, ω (j X) (j Y) = ω X Y) (hpos : ∀ X, X ≠ 0 → 0 < ω X (j X))
    (c : ℝ) (he : realWedge A ha ^ n = c • realWedge ω hs ^ n) :
    ∃ (V : (Fin n → ℂ) → E) (B : Matrix (Fin n) (Fin n) ℂ),
      Function.Bijective V ∧ B.PosDef ∧ B.det.re = c ∧ ∀ v,
        (star v ⬝ᵥ B *ᵥ v).re = A (V v) (j (V v)) ∧
        (star v ⬝ᵥ v).re = ω (V v) (j (V v)) := by
  obtain ⟨L, hL⟩ := exists_metric_frame j hjj ω hs hω hpos
  have hj := frameJ_sq j hjj L
  have ho := frameJ_orthogonal j hjj ω hs L hL
  obtain ⟨e, he'⟩ := exists_adapted _ hj ho hd
  have hunit : frameMatrix j ω L e = 1 := by
    rw [frameMatrix, pull_metric j ω hω L hL, fundamental_matrix _ ho e he']
  let f := Equiv.ofBijective (coordinates e) ⟨coordinates_injective e, coordinates_surjective e⟩
  refine ⟨L ∘ f.symm, frameMatrix j A L e, L.bijective.comp f.symm.bijective,
    frameMatrix_posDef j hjj A ha ht L e he' hp, ?_, ?_⟩
  · have hdet := (realWedge_equation j hjj A ha ht L e he' hp ω hs hω hpos c).mp he
    rw [hdet, hunit, det_one, mul_one, Complex.ofReal_re]
  · intro v
    have hv : coordinates e (f.symm v) = v := f.apply_symm_apply v
    have h₁ := frameMatrix_eval j hjj A ht L e he' (f.symm v) (f.symm v)
    have h₂ := frameMatrix_eval j hjj ω hω L e he' (f.symm v) (f.symm v)
    rw [hv] at h₁ h₂
    rw [hunit, one_mulVec] at h₂
    exact ⟨congrArg Complex.re h₁, congrArg Complex.re h₂⟩

end MAKH.Intrinsic
