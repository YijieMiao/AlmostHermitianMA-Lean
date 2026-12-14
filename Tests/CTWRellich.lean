module

import MAKH
noncomputable section

open Bundle Set Filter Topology MeasureTheory TopologicalSpace
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold
open MAKH.CTW
open SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

example :
    IsCompactOperator (SobolevH1.toLp (I:=I₀) (M:=M)) := rellich_toLp (E:=E) (M:=M)

