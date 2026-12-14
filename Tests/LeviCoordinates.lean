module

import MAKH

noncomputable section

open Bundle MAKH.Riemannian MAKH.Chart
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    {x : M} {X Y : Π t : M, TangentSpace 𝓘(ℝ, E) t}
    (hg : IsChartMetric U g) (hx : extChartAt 𝓘(ℝ, E) x x ∈ U) (hm : RepresentsMetric x g)
    (hX : MDiffAt (T% X) x)

include hg hx hm hX

example (hY : MDiffAt (T% Y) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x) : E) =
      nabla g (vectorCoordinates x X) (vectorCoordinates x Y) (extChartAt 𝓘(ℝ, E) x x) :=
  leviCivita_in_coordinates hg hx hm hX hY

example {u : M → ℝ} (hu : CMDiffAt 2 u x) (hY : CMDiffAt 1 (T% Y) x) :
    (d% (fun t ↦ (d% u t) (Y t)) x) (X x) -
      (d% u x) (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x)) =
      realHessian (christoffel g (extChartAt 𝓘(ℝ, E) x x))
        (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) (X x) (Y x) :=
  leviHessian_in_coordinates hg hx hm hu hX hY
