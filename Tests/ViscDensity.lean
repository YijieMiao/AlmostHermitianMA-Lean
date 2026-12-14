module

import MAKH

open MAKH MAKH.Intrinsic MAKH.Strong Matrix Module MAKH.Chart
open scoped RealInnerProductSpace ComplexOrder MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

example (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X) (B : Tensor E)
    (hs : ∀ X Y, B X Y = -B Y X) (htB : ∀ X Y, B (j X) (j Y) = B X Y)
    (hpB : ∀ X, X ≠ 0 → 0 < B X (j X)) :
    realWedge B hs ^ n ≠ 0 :=
  realWedge_power_ne_zero hd j hjj B hs htB hpB

example (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A B : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, e (.inr i) = frameJ T j (e (.inl i)))
    (hs : ∀ X Y, B X Y = -B Y X)
    (htB : ∀ X Y, B (j X) (j Y) = B X Y) (c : ℝ) :
    realWedge A ha ^ n = c • realWedge B hs ^ n ↔
      (frameMatrix j A T e).det = (c : ℂ) * (frameMatrix j B T e).det :=
  visc_realWedge_equation j hjj A ha ht T e hb B hs htB c

omit [FiniteDimensional ℝ E] in
example (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, e (.inr i) = frameJ T j (e (.inl i))) :
    (frameMatrix j A T e).PosSemidef ↔ ∀ X, 0 ≤ A X (j X) :=
  visc_frameMatrix_posSemidef_iff j hjj A ha ht T e hb

example (hd : finrank ℝ E = 2*n)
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
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z :=
  visc_density_subsolution hd hu hJ hjj A B ha ht hp hs htB hpB he hdiff hk hK hl hr hD
