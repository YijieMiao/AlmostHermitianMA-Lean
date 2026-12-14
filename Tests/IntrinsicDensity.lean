module

import MAKH

open MAKH.Intrinsic Matrix Module
open scoped ComplexOrder

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) (hd : finrank ℝ E = 2 * n)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (ω : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, ω X Y = -ω Y X)
    (hω : ∀ X Y, ω (j X) (j Y) = ω X Y) (hpos : ∀ X, X ≠ 0 → 0 < ω X (j X))
    (c : ℝ) (he : realWedge A ha ^ n = c • realWedge ω hs ^ n) :
    ∃ (V : (Fin n → ℂ) → E) (B : Matrix (Fin n) (Fin n) ℂ),
      Function.Bijective V ∧ B.PosDef ∧ B.det.re = c ∧ ∀ v,
        (star v ⬝ᵥ B *ᵥ v).re = A (V v) (j (V v)) ∧
        (star v ⬝ᵥ v).re = ω (V v) (j (V v)) :=
  matrix_of_density j hjj A ha ht hd hp ω hs hω hpos c he
