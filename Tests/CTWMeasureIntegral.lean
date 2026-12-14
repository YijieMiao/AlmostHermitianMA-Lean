module
import MAKH
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace MAKH.CTW

example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃L[ℝ] F) :
    ∃ d : ℝ, 0 < d ∧ ∀ f : F → ℝ, (∫ w, d * f (L w) ∂μ) = ∫ z, f z :=
  haar_change μ L

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example (p : M) (L : E ≃L[ℝ] F₀) (V : Opens F₀)
    (ht : MapsTo L.symm V (extChartAt I₀ p).target) (φ : 𝓓(V, ℝ)) {c : ℝ}
    (hL : ∀ f : F₀ → ℝ, (∫ w, c * f (L w) ∂(Module.finBasis ℝ E).addHaar) = ∫ z, f z)
    (ψ : M → ℝ) (hzero : ∀ q ∉ (chartAt E p).source, ψ q = 0)
    (hdensity : ∀ q ∈ (chartAt E p).source,
        chartVolumeDensity (I := I₀) p q * ψ q = c * φ (L (extChartAt I₀ p q)))
    (v : M → ℝ) :
    (∫ q, ψ q * v q ∂μ₀) =
      ∫ z in (V : Set F₀), φ z * v ((extChartAt I₀ p).symm (L.symm z)) :=
  integral_of_chart_test p L V ht φ hL ψ hzero hdensity v

end MAKH.CTW
