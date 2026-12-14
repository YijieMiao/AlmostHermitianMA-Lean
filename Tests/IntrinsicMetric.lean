module

import MAKH

open MAKH.Intrinsic
open scoped RealInnerProductSpace

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (ω : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, ω X Y = -ω Y X)
    (ht : ∀ X Y, ω (j X) (j Y) = ω X Y) (hp : ∀ X, X ≠ 0 → 0 < ω X (j X)) :
    ∃ T : E ≃L[ℝ] E, ∀ X Y, ω (T X) (j (T Y)) = ⟪X, Y⟫ :=
  exists_metric_frame j hjj ω hs ht hp
