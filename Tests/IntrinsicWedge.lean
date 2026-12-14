module

import MAKH

open MAKH MAKH.Intrinsic Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (J : E →L[ℝ] E) (hJJ : ∀ X, J (J X) = -X)
  (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (hb : ∀ i, b (.inr i) = J (b (.inl i)))
  (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J X) (J Y) = A X Y)

include hJJ hb ha ht in
example (X Y : E) : wedgeEval ![X, Y] (asWedge J A b) = A X Y :=
  asWedge_eval J hJJ A ha ht b hb X Y

include hJJ hb ha ht in
example (ho : ∀ X, ‖J X‖ = ‖X‖) :
    asWedge J A b ^ n = (formMatrix J A b).det.re • asWedge J (fundamental J) b ^ n :=
  asWedge_top J hJJ ho A ha ht b hb

example {I : E → E →L[ℝ] E} {x : E} (hII : ∀ X, I x (I x X) = -X)
    (ho : ∀ X, ‖I x X‖ = ‖X‖) (he : ∀ i, b (.inr i) = I x (b (.inl i)))
    (u : E → ℝ) (hu : ∀ X, X ≠ 0 → 0 < deformedForm I u x X (I x X))
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hχ : ∀ X Y, χ X Y = -χ Y X)
    (hχJ : ∀ X Y, χ (I x X) (I x Y) = χ X Y) (hχp : ∀ X, X ≠ 0 → 0 < χ X (I x X))
    (F β : ℝ) :
    asWedge (I x) (deformedForm I u x) b ^ n =
        Real.exp (F + β) • asWedge (I x) χ b ^ n ↔
      (formMatrix (I x) (deformedForm I u x) b).det =
        (Real.exp (F + β) : ℂ) * (formMatrix (I x) χ b).det :=
  ma_equation_iff hII ho b he u hu χ hχ hχJ hχp F β
