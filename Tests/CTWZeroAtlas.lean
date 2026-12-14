module

import MAKH

open MAKH MAKH.Abp MAKH.AH MAKH.CTW Set Metric MeasureTheory Module Bundle
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M}

example : PositiveChartDensity μ ν ↔
    ∀ p : M, ∃ d : E → ℝ, ContinuousOn d (chartAt E p).target ∧
      (∀ y ∈ (chartAt E p).target, 0 < d y) ∧
      ∀ s : Set E, IsCompact s → s ⊆ (chartAt E p).target →
        Measure.map (chartAt E p).symm ((μ.restrict s).withDensity (fun z ↦ ENNReal.ofReal (d z))) =
          ν.restrict ((chartAt E p).source ∩ (chartAt E p) ⁻¹' s) := Iff.rfl

example (hν : PositiveChartDensity μ ν) (P : M × ℝ) (hp : validPatch E P) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c • patchMeasure μ P ≤ ν :=
  patch_domination μ hν P hp

variable [μ.IsAddHaarMeasure] [CompactSpace M]

example [IsFiniteMeasure ν] (hν : PositiveChartDensity μ ν) (W : List (M × ℝ))
    (hW : ∀ P ∈ W, validPatch E P) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : M → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∫ x, g x ∂atlasMeasure μ W) ≤ C * ∫ x, g x ∂ν :=
  integral_atlas_le μ hν W hW

example [Nonempty M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
    [IsProbabilityMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) {w : M → ℝ} (hc : Continuous w)
    {G : M → M → ℝ} (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 :=
  c0_of_green μ hd hJ hw hχ hν hc hg hi ha hb K
