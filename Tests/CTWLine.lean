module

import MAKH

open Filter Topology Matrix
open scoped RealInnerProductSpace ComplexOrder

open MAKH MAKH.CTW

open Intrinsic Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

example {A H : Tensor E} (ha : ∀ X Y, A X Y = -A Y X)
    (hh : ∀ X Y, H X Y = -H Y X) (t : ℝ) (X Y : E) :
    (A+t • H) X Y = -(A+t • H) Y X :=
  line_skew ha hh t X Y

example (j : E →L[ℝ] E) (A H : Tensor E)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (t : ℝ) :
    frameMatrix j (A+t • H) T e = frameMatrix j A T e + t • frameMatrix j H T e :=
  frame_line j A H T e t

variable [FiniteDimensional ℝ E]

example (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A H : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (hat : ∀ X Y, A (j X) (j Y) = A X Y) (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hh : ∀ X Y, H X Y = -H Y X) (hht : ∀ X Y, H (j X) (j Y) = H X Y)
    (T : E ≃L[ℝ] E) (hT : ∀ X Y, A (T X) (j (T Y)) = ⟪X,Y⟫)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, e (.inr i) = frameJ T j (e (.inl i))) (r : ℝ) :
    LogVariation n A H ha hh r ↔
      r = ∑ i : Fin n, H (T (e (.inl i))) (j (T (e (.inl i)))) :=
  logVariation_iff_trace j hjj A H ha hat hp hh hht T hT e he r

example (hd : Module.finrank ℝ E = 2*n)
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A H : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (hat : ∀ X Y, A (j X) (j Y) = A X Y) (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hh : ∀ X Y, H X Y = -H Y X) (hht : ∀ X Y, H (j X) (j Y) = H X Y) :
    ∃! r : ℝ, LogVariation n A H ha hh r :=
  exists_unique_logVariation hd j hjj A H ha hat hp hh hht

example (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) (r : ℝ) :
    LogVariation n A H ha hh r ↔
      ∃ q : ℝ → ℝ, HasDerivAt q r 0 ∧ ∀ᶠ t : ℝ in 𝓝 0,
        realWedge (A+t • H) (line_skew ha hh t) ^ n =
          Real.exp (q t) • realWedge A ha ^ n := Iff.rfl
