module

import MAKH

open Bundle MAKH.Mollify
open scoped Manifold

example {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
    [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M] : ChartDistance E M :=
  riemannian_chart_distance
