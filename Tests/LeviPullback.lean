module

import MAKH

noncomputable section

open Bundle MAKH.Riemannian MAKH.Chart
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {x : M} {X Y : Π t : M, TangentSpace 𝓘(ℝ, E) t}

example (x : M) : IsChartMetric (extChartAt 𝓘(ℝ, E) x).target (chartMetric x) :=
  chartMetric_isChartMetric x

example (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x) : E) =
      nabla (chartMetric x) (vectorCoordinates x X) (vectorCoordinates x Y)
        (extChartAt 𝓘(ℝ, E) x x) :=
  leviCivita_chartMetric hX hY

example {u : M → ℝ} (hu : CMDiffAt 2 u x)
    (hX : MDiffAt (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    (d% (fun t ↦ (d% u t) (Y t)) x) (X x) -
      (d% u x) (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x)) =
      realHessian (christoffel (chartMetric x) (extChartAt 𝓘(ℝ, E) x x))
        (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) (X x) (Y x) :=
  leviHessian_chartMetric hu hX hY

example {u : M → ℝ} (hu : CMDiffAt 2 u x)
    (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    leviHessian u X Y x = leviHessian u Y X x :=
  leviHessian_symm hu hX hY
