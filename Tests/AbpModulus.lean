module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {ι : Type*}
  {u : ι → C(M,ℝ)} {K₀ : ℝ}
variable [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {F : ι → M → ℝ} {b : ι → ℝ} {K : ℝ}

example (W : List (M × ℝ)) (hW : ∀ P ∈ W, validPatch E P)
    (hu : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (u i))
    (hK : 0 ≤ K₀) (hb : ∀ i x, |u i x| ≤ K₀)
    (hD : ∀ (p : M) (R : ℝ), 0 < R → closedBall (chartAt E p p) R ⊆ (chartAt E p).target →
      ∃ C : ℝ, ∀ i, (∫ x in closedBall (chartAt E p p) R,
        ‖fderiv ℝ (localPotential E (u i) p) x‖ ∂μ) ≤ C)
    (w : ℕ → ι) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (∫ y, |u (w (τ i)) y - u (w (τ j)) y| ∂atlasMeasure μ W) < ε :=
  rellich_atlas μ W hW hu hK hb hD w

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ∀ i, solution n hw hχ (u i) (F i) (b i))
    (hF : ∀ i x, |F i x| ≤ K) (hK : 0 ≤ K₀) (hb : ∀ i x, |u i x| ≤ K₀)
    (hD : ∀ (p : M) (R : ℝ), 0 < R → closedBall (chartAt E p p) R ⊆ (chartAt E p).target →
      ∃ C : ℝ, ∀ i, (∫ x in closedBall (chartAt E p p) R,
        ‖fderiv ℝ (localPotential E (u i) p) x‖ ∂μ) ≤ C) :
    UniformEquicontinuous (fun i x ↦ u i x) ∧
      ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧
        Tendsto θ (𝓝[>] 0) (𝓝 0) ∧ ∀ i x y, |u i x - u i y| ≤ θ (dist x y) :=
  common_modulus μ hd hJ hw hχ hu hF hK hb hD

end MAKH.Abp
end
