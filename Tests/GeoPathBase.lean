module
import MAKH

open Bundle TauCeti.Manifold Set Metric
open scoped ContDiff Manifold Topology
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

example [CompactSpace M] :
    ∃ r : ℝ, 0 < r ∧ ∀ z : TangentBundle I M, ‖z.2‖ ≤ r →
      ContMDiffAt I.tangent I ∞ (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2) z :=
  MAKH.GeoPath.uniform_exp
