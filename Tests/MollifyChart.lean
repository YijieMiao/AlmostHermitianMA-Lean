module

import MAKH

open Set Filter Topology MAKH MAKH.Mollify
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [MetricSpace M]

example {F : M → ℝ} {Ω : ℝ → ℝ} {R : ℝ} (hm : IsDataModulus F Ω R) :
    UniformContinuous F := uniform_of_modulus hm

variable [ChartedSpace E M]

example : ChartDistance E M ↔ ∀ x : M, ∃ (K : ℝ), 1 ≤ K ∧
    (∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
       dist (chartAt E x y) (chartAt E x z) ≤ K * dist y z) ∧
    (∃ V ∈ 𝓝 (chartAt E x x), ∀ y ∈ V, ∀ z ∈ V,
       dist ((chartAt E x).symm y) ((chartAt E x).symm z) ≤ K * dist y z) := Iff.rfl

variable [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

example [CompactSpace M] (hd : ChartDistance E M)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * dist x y :=
  smooth_lipschitz hd hf

example [FiniteDimensional ℝ E] (hd : ChartDistance E M) (x : M) :
    ∃ (W : Set M) (D : ℝ), IsOpen W ∧ x ∈ W ∧ 1 ≤ D ∧
      ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R A ε : ℝ), IsDataModulus F Ω R →
      (∀ y, |F y| ≤ A) → 0 < ε →
      ∃ g : M → ℝ, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ g W ∧
        (∀ y ∈ W, |g y| ≤ A ∧ |g y - F y| ≤ ε) ∧
        ∀ y ∈ W, ∀ z ∈ W, D * dist y z ≤ R → |g y - g z| ≤ Ω (D * dist y z) :=
  local_smoothing hd x
