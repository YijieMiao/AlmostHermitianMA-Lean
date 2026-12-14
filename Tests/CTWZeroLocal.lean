module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}

example (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (n : ℕ)
    (P : M × ℝ) (hp : validPatch E P) :
    ∃ (c : (M → ℝ) → ℝ) (C : ℝ), ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∫ x, |Real.log (1-u x)-c u| ∂patchMeasure μ P) ≤ C :=
  log_patch_center μ hJ hw hχ n P hp

end MAKH.Abp
end
