module

import MAKH

open MAKH MAKH.Strong MAKH.Chart MAKH.Intrinsic Module Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

example (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    (he : realWedge A ha ^ n = realWedge B hs ^ n) :
    ∃ (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E),
      (∀ X Y, B (T X) (j (T Y)) = ⟪X,Y⟫) ∧
      (∀ i, T (e (.inr i)) = j (T (e (.inl i)))) ∧
      0 ≤ ∑ i : Fin n, (A (T (e (.inl i))) (j (T (e (.inl i)))) -
        B (T (e (.inl i))) (j (T (e (.inl i))))) :=
  density_frame hd j hj A B ha ht hp hs htB hpB he

example (hd : finrank ℝ E = 2*n)
    {J : E → E →L[ℝ] E} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hJ : DifferentiableAt ℝ J z) (hjj : ∀ X, J z (J z X) = -X) (A B : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J z X) (J z Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (J z X))
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (J z X) (J z Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (J z X))
    (he : realWedge A ha ^ n = realWedge B hs ^ n)
    (hdiff : ∀ X, A X (J z X) - B X (J z X) = complexHessian J u z X (J z X))
    {k K D : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hl : ∀ X, k * ‖X‖ ^ 2 ≤ B X (J z X)) (hr : ∀ X, B X (J z X) ≤ K * ‖X‖ ^ 2)
    (hD : ‖fderiv ℝ J z‖ ≤ D) :
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z :=
  density_subsolution hd hu hJ hjj A B ha ht hp hs htB hpB he hdiff hk hK hl hr hD
