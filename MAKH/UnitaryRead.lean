module

public import MAKH.UnitaryTensor
public import MAKH.GeoPathParallelLip

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- Write an endomorphism along a path in a moving parallel orthogonal frame. -/
theorem pull_along {x : M} {γ : ℝ → M}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (γ t)}
    (hP : Transport (x:=x) (I:=I₀) γ P)
    (B : ∀ t, TangentSpace I₀ (γ t) →L[ℝ] TangentSpace I₀ (γ t)) :
    ∃ A : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ∀ t ∈ Icc (0:ℝ) 1,
      (∀ X, P t (A t X) = B t (P t X)) ∧ ∀ X Y, ⟪A t X,Y⟫ = ⟪B t (P t X),P t Y⟫ := by
  suffices ex : ∀ t, ∃ A : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x,
      t ∈ Icc (0:ℝ) 1 →
      (∀ X, P t (A X) = B t (P t X)) ∧ ∀ X Y, ⟪A X,Y⟫ = ⟪B t (P t X),P t Y⟫ by
    choose A h using ex
    exact ⟨A,h⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · obtain ⟨U,hU⟩ := (hP t ht).1
    let A := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((B t).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
    have ha (X) : U (A X) = B t (U X) := U.apply_symm_apply _
    refine ⟨A,fun _ => ⟨fun X => by rw [hU,hU,ha], fun X Y => ?_⟩⟩
    rw [← U.inner_map_map (A X) Y,ha,hU,hU]
  · exact ⟨0,fun h => (ht h).elim⟩

end MAKH.GeoPath
