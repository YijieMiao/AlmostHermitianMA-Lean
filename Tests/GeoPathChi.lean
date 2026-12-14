module

import MAKH

open Bundle MAKH.AH MAKH.GeoPath
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {χ : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)

example (hj : IsComplexField j) (hχ : IsPositiveForm j χ) :
    ∃ g : ContMDiffRiemannianMetric I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x),
      ∀ p (X Y : TangentSpace I₀ p), g.inner p X Y = χ p X (j p Y) :=
  ⟨chiMetric hj hχ, fun _ _ _ ↦ rfl⟩

example (hj : IsComplexField j) (hχ : IsPositiveForm j χ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) :=
      ⟨(chiMetric hj hχ).toRiemannianMetric⟩
    IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x) ∧
    IsPositiveForm j χ ∧ ∀ p (X Y : TangentSpace I₀ p), inner ℝ X Y = χ p X (j p Y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨(chiMetric hj hχ).toRiemannianMetric⟩
  exact ⟨inferInstance,hχ,fun _ _ _ ↦ rfl⟩
