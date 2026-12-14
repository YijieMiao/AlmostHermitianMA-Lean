module

import MAKH

open MAKH MAKH.AH MAKH.Abp Filter Topology Module Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → (∀ y, |F y| ≤ K) →
        ∀ x y, |φ x - φ y| ≤ θ (dist x y) :=
  MAKH.Abp.lemma_2_1 hd hJ hw hχ K

example [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hν : PositiveChartDensity μ ν) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂ν :=
  MAKH.Abp.estimate_2_3 μ hd hJ hw hχ hν K
