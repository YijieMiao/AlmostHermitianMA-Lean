module

public import MAKH.GeoPathParallelCoord

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)


open MAKH.Riemannian

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

/-- Coordinate representation of functions on three tangent vectors at one base point. -/
def inTripleChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ)
    (p : M) (v : E × E × E × E) : ℝ :=
  f ((extChartAt 𝓘(ℝ,E) p).symm v.1)
    (chartTangent p v.1 v.2.1) (chartTangent p v.1 v.2.2.1) (chartTangent p v.1 v.2.2.2)

def SmoothTriple (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ) : Prop :=
  ∀ (p : M) (v : E × E × E × E), v.1 ∈ (extChartAt 𝓘(ℝ,E) p).target →
    ContDiffAt ℝ 1 (inTripleChart E f p) v

end MAKH.GeoPath
