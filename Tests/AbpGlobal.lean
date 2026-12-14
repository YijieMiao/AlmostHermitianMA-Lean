module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {K a D ρ K₀ d : ℝ} {W : List (M × ℝ)}
variable [CompactSpace M] [Nonempty M]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M]

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ (W : List (M × ℝ)) (a D ρ : ℝ), 0 < a ∧ 0 < D ∧ 0 < ρ ∧
      (∀ P ∈ W, validPatch E P) ∧
      ∀ q, ∃ P ∈ W, ρ ≤ P.2 ∧ ChartBound n hw hχ K a D P.1 q P.2 :=
  uniform_charts hd hJ hw hχ K

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∃ (W : List (M × ℝ)) (C : ℝ), 0 < C ∧ (∀ P ∈ W, validPatch E P) ∧
      (∀ q, ∃ P ∈ W, q ∈ (chartAt E P.1).source ∧
        chartAt E P.1 q ∈ closedBall (chartAt E P.1 P.1) P.2) ∧
      ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
        solution n hw hχ φ F b → solution n hw hχ v G c →
        (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
        (∀ y, -K₀ ≤ φ y) → (∀ y, -K₀ ≤ v y) →
        ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂atlasMeasure μ W :=
  relative_abp μ hd hJ hw hχ K K₀ hK

end MAKH.Abp
end
