module

import MAKH

open Bundle MAKH.AH MAKH.GeoPath
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

example {φ : M → ℝ} {x : M} {G : ℝ}
    (h : ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x‖ ≤ G) : ‖mvfderiv 𝓘(ℝ,E) φ x‖ ≤ G :=
  mvf_bound h

example [IsManifold 𝓘(ℝ,E) ∞ M] (j : EndField E M) (ωg : TwoField E M)
    (hm : ∀ p (X Y : TangentSpace 𝓘(ℝ,E) p), ωg p X (j p Y) = inner ℝ X Y)
    (x : M) (X : TangentSpace 𝓘(ℝ,E) x) :
    atCenter ωg x X (inFrame j x (chartAt E x x) X) = ‖X‖^2 :=
  center_metric j ωg hm x X
