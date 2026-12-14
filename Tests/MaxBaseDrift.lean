module

import MAKH

noncomputable section
open Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

example (J : EndField E M) (hJ : IsComplexField J) (p : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (X Y : E) :
    let q := (extChartAt I₀ p).symm z
    Chart.driftMap (chartGamma E q) (inFrame J q) (chartAt E q q)
        (chartTangent p z X) (chartTangent p z Y) =
      chartTangent p z (Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z X Y) :=
  driftMap_chart J hJ p z hz X Y

example (J : EndField E M) (hJ : IsComplexField J) (p : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (X : E) :
    let q := (extChartAt I₀ p).symm z
    Chart.drift (chartGamma E q) (inFrame J q) (chartAt E q q) (chartTangent p z X) =
      chartTangent p z (Chart.drift (Chart.christoffel (chartMetric p) z) (inFrame J p) z X) :=
  drift_chart J hJ p z hz X

example [CompactSpace M] (J : EndField E M) (hJ : IsComplexField J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (x : M) (X Y : TangentSpace I₀ x),
      ‖TwoPoint.raw J x X Y‖ ≤ H*‖X‖*‖Y‖ :=
  uniform_raw J hJ

example (J : EndField E M) (hJ : IsComplexField J) :
    SmoothPair E (fun x X Y => inner ℝ (J x X) Y) :=
  smoothPair_j J hJ

example (J : EndField E M) (hJ : IsComplexField J) :
    SmoothPair E (fun x X Y => inner ℝ (TwoPoint.raw J x X X) Y) :=
  smoothPair_raw J hJ

end MAKH.GeoPath
