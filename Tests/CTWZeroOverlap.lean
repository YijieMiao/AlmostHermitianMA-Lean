module

import MAKH

open MAKH MAKH.Abp MAKH.AH Bundle Set MeasureTheory Metric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]

example (P : M × ℝ) : patchOpen E P =
    (chartAt E P.1).source ∩ (chartAt E P.1) ⁻¹' ball (chartAt E P.1 P.1) (2 * P.2) := rfl

example {P Q : M × ℝ} (hp : validPatch E P) (hq : validPatch E Q)
    {x : M} (hx : x ∈ patchOpen E P) (hy : x ∈ patchOpen E Q) :
    ∃ (s : Set E) (δ : ℝ), IsCompact s ∧ s ⊆ (chartAt E P.1).target ∧
      0 < μ.real s ∧ 0 < δ ∧ ∀ g : M → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫ z in s, g ((chartAt E P.1).symm z) ∂μ) ≤ (∫ x, g x ∂patchMeasure μ P) ∧
        δ * (∫ z in s, g ((chartAt E P.1).symm z) ∂μ) ≤ ∫ x, g x ∂patchMeasure μ Q :=
  patch_overlap_integrals μ hp hq hx hy

example {P Q : M × ℝ} (hp : validPatch E P) (hq : validPatch E Q)
    {x : M} (hx : x ∈ patchOpen E P) (hy : x ∈ patchOpen E Q) (A B : ℝ) :
    ∃ L : ℝ, ∀ (f : M → ℝ), Continuous f → ∀ a b : ℝ,
      (∫ y, |f y - a| ∂patchMeasure μ P) ≤ A →
      (∫ y, |f y - b| ∂patchMeasure μ Q) ≤ B → |a-b| ≤ L :=
  patch_centers_distance μ hp hq hx hy A B
