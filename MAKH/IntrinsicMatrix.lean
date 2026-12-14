module

public import MAKH.IntrinsicTrace
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# From a real (1,1)-form to its actual complex matrix

A is an arbitrary real bilinear form satisfying antisymmetry and J-invariance.
Its Hermitian pairing is A(X,JY) + i A(X,Y). We prove the coordinate formula
by expanding both arguments in a real frame and prove both directions of
the positivity criterion. No determinant or positivity conclusion is built
into the definition of the matrix.
-/

noncomputable section

namespace MAKH.Intrinsic

open Matrix Module
open scoped ComplexOrder RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def dx (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (i : Fin n) : Dual ℝ E :=
  b.toBasis.dualBasis (.inl i)

def dy (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (i : Fin n) : Dual ℝ E :=
  b.toBasis.dualBasis (.inr i)

def coordinates (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (X : E) (i : Fin n) : ℂ :=
  ⟨dx b i X, dy b i X⟩

theorem coordinates_zero (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) : coordinates b 0 = 0 := by
  funext i
  apply Complex.ext <;> simp [coordinates]

theorem coordinates_surjective (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Function.Surjective (coordinates b) := by
  intro z
  let v := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  refine ⟨b.toBasis.equivFun.symm v, ?_⟩
  funext i
  apply Complex.ext
  · simpa only [coordinates, dx, Basis.dualBasis_apply, Basis.coord_apply, v, Sum.elim_inl] using b.toBasis.coord_equivFun_symm (.inl i) v
  · simpa only [coordinates, dy, Basis.dualBasis_apply, Basis.coord_apply, v, Sum.elim_inr] using b.toBasis.coord_equivFun_symm (.inr i) v

theorem coordinates_injective (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Function.Injective (coordinates b) := by
  intro X Y h
  apply b.toBasis.equivFun.injective
  funext i
  rcases i with i | i
  · simpa only [coordinates, dx, Basis.dualBasis_apply, Basis.equivFun_apply] using congrArg Complex.re (congrFun h i)
  · simpa only [coordinates, dy, Basis.dualBasis_apply, Basis.equivFun_apply] using congrArg Complex.im (congrFun h i)

variable (J : E →L[ℝ] E) (hJJ : ∀ X, J (J X) = -X)
  (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X)
  (ht : ∀ X Y, A (J X) (J Y) = A X Y)
  (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (hb : ∀ i, b (.inr i) = J (b (.inl i)))

/-- The pairing is conjugate-linear in X and linear in Y. -/
def formPair (X Y : E) : ℂ := ⟨A X (J Y), A X Y⟩

def formMatrix : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ formPair J A (b (.inl i)) (b (.inl j))

include hJJ ht in
theorem form_J_left (X Y : E) : A (J X) Y = -A X (J Y) := by
  have h := ht X (J Y)
  rw [hJJ, map_neg] at h
  linarith only [h]

include hJJ ha ht in
theorem formMatrix_hermitian : (formMatrix J A b).IsHermitian := by
  change (formMatrix J A b)ᴴ = formMatrix J A b
  ext i j
  rw [Matrix.conjTranspose_apply, formMatrix, Matrix.of_apply, Matrix.of_apply]
  apply Complex.ext
  · change A (b (.inl j)) (J (b (.inl i))) = A (b (.inl i)) (J (b (.inl j)))
    rw [ha, form_J_left J hJJ A ht, neg_neg]
  · exact (ha _ _).symm

include hb in
private theorem sum_coordinates (L : E →L[ℝ] ℝ) (X : E) :
    (∑ i, (dx b i X * L (b (.inl i)) + dy b i X * L (J (b (.inl i))))) = L X := by
  have h := congrArg L (b.sum_repr' X)
  rw [Fintype.sum_sum_type, map_add] at h
  simp only [map_sum, map_smul, smul_eq_mul, hb] at h
  simp only [Finset.sum_add_distrib, dx, dy, dual_inner, hb]
  exact h

private theorem re_sum (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reCLM f Finset.univ

private theorem im_sum (f : Fin n → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
  map_sum Complex.imCLM f Finset.univ

include hJJ ht hb in
private theorem expand_left (X Y : E) :
    (∑ i, star (coordinates b X i) * formPair J A (b (.inl i)) Y) = formPair J A X Y := by
  apply Complex.ext
  · rw [re_sum]
    refine Eq.trans ?_ (sum_coordinates J b hb (A.flip (J Y)) X)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coordinates, formPair, ht]
  · rw [im_sum]
    refine Eq.trans ?_ (sum_coordinates J b hb (A.flip Y) X)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coordinates, formPair, form_J_left J hJJ A ht]

include hJJ hb in
private theorem expand_right (X Y : E) :
    (∑ i, formPair J A X (b (.inl i)) * coordinates b Y i) = formPair J A X Y := by
  apply Complex.ext
  · rw [re_sum]
    refine Eq.trans ?_ (sum_coordinates J b hb ((A X).comp J) Y)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coordinates, formPair, hJJ]
    ring
  · rw [im_sum]
    refine Eq.trans ?_ (sum_coordinates J b hb (A X) Y)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [coordinates, formPair]
    ring

include hJJ ht hb in
/-- The matrix recovers the entire original pair, including mixed arguments. -/
theorem formMatrix_eval (X Y : E) :
    star (coordinates b X) ⬝ᵥ (formMatrix J A b *ᵥ coordinates b Y) =
      (⟨A X (J Y), A X Y⟩ : ℂ) := by
  refine Eq.trans ?_ (expand_left J hJJ A ht b hb X Y)
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg ((star (coordinates b X i)) * ·) (expand_right J hJJ A b hb (b (.inl i)) Y)

include hJJ ha ht hb in
theorem formMatrix_posDef_iff :
    (formMatrix J A b).PosDef ↔ ∀ X, X ≠ 0 → 0 < A X (J X) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hp⟩ X hX
    have hne : coordinates b X ≠ 0 := fun h ↦ hX
      (coordinates_injective b (h.trans (coordinates_zero b).symm))
    have h := hp hne
    rw [formMatrix_eval J hJJ A ht b hb X X] at h
    exact (Complex.pos_iff.mp h).1
  · intro h
    refine ⟨formMatrix_hermitian J hJJ A ha ht b, ?_⟩
    intro z hz
    obtain ⟨X, rfl⟩ := coordinates_surjective b z
    rw [formMatrix_eval J hJJ A ht b hb X X, Complex.pos_iff]
    have hn : X ≠ 0 := fun he ↦ hz (he ▸ coordinates_zero b)
    exact ⟨h X hn, show 0 = A X X from by linarith only [ha X X]⟩

end MAKH.Intrinsic
