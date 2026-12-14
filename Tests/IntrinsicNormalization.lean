module

import MAKH

open MAKH MAKH.Intrinsic

example {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [Nonempty M] {n : ℕ} (hd : Module.finrank ℝ E = 2 * n)
    (φ F G : M → ℝ) (β : ℝ) (J : M → E → E →L[ℝ] E)
    (ω χ : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hφ : Continuous φ)
    (hu : ∀ x, ContDiffAt ℝ 2 (localPotential E φ x) (chartAt E x x))
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hjj : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hs : ∀ x X Y, ω x X Y = -ω x Y X)
    (ht : ∀ x X Y, ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ω x X Y)
    (hp : ∀ x X, X ≠ 0 → 0 < ω x X (J x (chartAt E x x) X))
    (hχ : ∀ x X Y, χ x X Y = -χ x Y X)
    (had : ∀ x X, X ≠ 0 → 0 < potentialForm φ J ω x X (J x (chartAt E x x) X))
    (hg : ∀ x, realWedge (ω x) (hs x) ^ n =
      Real.exp (G x) • realWedge (χ x) (hχ x) ^ n)
    (he : ∀ x, realWedge (potentialForm φ J ω x) (potentialForm_skew φ J ω x (hs x)) ^ n =
      Real.exp (F x + β) • realWedge (χ x) (hχ x) ^ n) :
    ∃ x y, (∀ z, φ x ≤ φ z) ∧ (∀ z, φ z ≤ φ y) ∧
      G x - F x ≤ β ∧ β ≤ G y - F y :=
  normalization_of_forms hd φ F G β J ω χ hφ hu hJ hjj hs ht hp hχ had hg he
