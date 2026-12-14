module

public import MAKH.CTWMeasureIntegral
public import MAKH.CTWMeasureExtend

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace MAKH.CTW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

/-- Every compactly supported coordinate test gives a single smooth
global test, independently of the residual being tested. -/
theorem chart_test (p : M) (L : E ≃L[ℝ] F₀) (V : Opens F₀)
    (ht : MapsTo L.symm V (extChartAt I₀ p).target) (φ : 𝓓(V, ℝ)) :
    ∃ ψ : C^∞⟮I₀,M; ℝ⟯, ∀ v : C(M, ℝ), (∫ q, ψ q * v q ∂μ₀) =
      ∫ z in (V : Set F₀), φ z * v ((extChartAt I₀ p).symm (L.symm z)) := by
  let : MeasurableSpace E := extChartAtMeasurableSpaceE
  let : BorelSpace E := extChartAtBorelSpaceE
  obtain ⟨c, _, hL⟩ := haar_change (Module.finBasis ℝ E).addHaar L
  obtain ⟨ψ, hz, hd⟩ := extend_chart_test p L V ht φ c
  exact ⟨ψ, fun v ↦ integral_of_chart_test p L V ht φ hL ψ hz hd v⟩

end MAKH.CTW
