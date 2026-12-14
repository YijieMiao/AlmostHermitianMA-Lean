module

import MAKH

open Bundle Set Filter Topology MAKH MAKH.Mollify
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

example {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R : ℝ), IsDataModulus F Ω R →
      (∀ x, |F x| ≤ A) →
      (DiniAt Ω R 1 → DiniAt (fun r => C * (Ω (C*r) + r)) (R/C) 1) ∧
      (DiniAt Ω R (1/2) → DiniAt (fun r => C * (Ω (C*r) + r)) (R/C) (1/2)) ∧
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧
        IsDataModulus (G n) (fun r => C * (Ω (C*r) + r)) (R/C) :=
  riemannian_smooth_approximation (M := M) (E := E) ha

example {A H α : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) (hα : 0 < α) (h1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧
        ∀ x y, |G n x - G n y| ≤ B * dist x y ^ α :=
  riemannian_holder_approximation (M := M) (E := E) ha hh hα h1
