module

import MAKH

open Filter Topology Set MAKH MAKH.Mollify
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

example (hd : ChartDistance E M) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R : ℝ), IsDataModulus F Ω R →
      (∀ x, |F x| ≤ A) → ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧
        IsDataModulus (G n) (fun r => C * (Ω (C*r) + r)) (R/C) :=
  smooth_approximation hd ha
