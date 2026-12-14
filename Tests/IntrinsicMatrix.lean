module

import MAKH

open MAKH.Intrinsic Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (J : E →L[ℝ] E) (hJJ : ∀ X, J (J X) = -X)
  (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (hb : ∀ i, b (.inr i) = J (b (.inl i)))
  (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J X) (J Y) = A X Y)

include hJJ hb ht in
example (X Y : E) :
    star (coordinates b X) ⬝ᵥ (formMatrix J A b *ᵥ coordinates b Y) =
      (⟨A X (J Y), A X Y⟩ : ℂ) :=
  formMatrix_eval J hJJ A ht b hb X Y

include hJJ hb ht ha in
example : (formMatrix J A b).PosDef ↔ ∀ X, X ≠ 0 → 0 < A X (J X) :=
  formMatrix_posDef_iff J hJJ A ha ht b hb
