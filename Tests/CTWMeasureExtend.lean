module
import MAKH
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace MAKH.CTW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀
example (p : M) (L : E ≃L[ℝ] F₀) (V : Opens F₀)
    (ht : MapsTo L.symm V (extChartAt I₀ p).target) (φ : 𝓓(V, ℝ)) (c : ℝ) :
    ∃ ψ : C^∞⟮I₀,M; ℝ⟯, (∀ q ∉ (chartAt E p).source, ψ q = 0) ∧
      ∀ q ∈ (chartAt E p).source,
        chartVolumeDensity (I := I₀) p q * ψ q = c * φ (L (extChartAt I₀ p q)) :=
  extend_chart_test p L V ht φ c
end MAKH.CTW
