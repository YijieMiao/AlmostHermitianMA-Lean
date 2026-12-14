module
import MAKH

open Bundle Set MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold MAKH.CTW
open scoped ContDiff Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example [MeasurableSpace E] [BorelSpace E] {d : Type*} [Fintype d]
    (L : E ≃L[ℝ] EuclideanSpace ℝ d) :
    ∃ c : ℝ≥0∞, Measure.map L (Module.finBasis ℝ E).addHaar = c • volume :=
  chart_haar_factor L

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "F₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

example (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀)
    (hp : L (extChartAt I₀ p p) ∈ Ω) (ht : MapsTo L.symm Ω (extChartAt I₀ p).target) :
    ∃ (U : Opens M) (V : Opens F₀) (C : ℝ), p ∈ U ∧
      IsCompact (closure (V : Set F₀)) ∧ closure (V : Set F₀) ⊆ Ω ∧ 0 < C ∧
      ∀ (u : Lp ℝ 2 μ₀) (v : Lp ℝ 2 (volume.restrict (V : Set F₀))),
        (v =ᵐ[volume.restrict (V : Set F₀)] (fun z => u ((extChartAt I₀ p).symm (L.symm z)))) →
        (∫ x in (U : Set M), ‖u x‖ ^ 2 ∂μ₀) ≤ C * ‖v‖ ^ 2 :=
  local_rellich_comparison p L Ω hp ht
