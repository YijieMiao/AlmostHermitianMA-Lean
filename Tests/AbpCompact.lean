module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong MAKH.CTW Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {ν : Measure M}

example [IsFiniteMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : M → ℝ) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      (∀ y, -K₀ ≤ φ y) → (∀ y, -K₀ ≤ v y) →
      (∀ y, |φ y-v y| ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂ν) :=
  relative_abp_volume μ hd hJ hw hχ hν K K₀ hK

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K K₀ : ℝ) (hK : 0 ≤ K₀)
    (hC : ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
      ∀ y, |φ y| ≤ K₀) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) :=
  modulus_of_c0 μ hd hJ hw hχ K K₀ hK hC

example [IsProbabilityMeasure ν] (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) {w : M → ℝ} (hc : Continuous w)
    {G : M → M → ℝ} (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) :=
  modulus_of_green μ hd hJ hw hχ hν hc hg hi ha hb K

end MAKH.Abp
end
