module

public import MAKH.UnitaryRead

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


/-- Parallel-frame representatives of J and its radial derivative, with
identification at the origin even when the initial point is a dependent argument. -/
theorem pull_complex {x : M} {γ : ℝ → M}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (γ t)}
    (hP : Transport (x:=x) (I:=I₀) γ P)
    (h0 : ∀ X, P 0 X = X) (hx : γ 0 = x)
    (J : EndField E M) (hJ : IsComplexField J)
    (ho : ∀ p (X : TangentSpace I₀ p), ‖J p X‖ = ‖X‖) (v : TangentSpace I₀ x) :
    ∃ A D : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x,
      A 0 = J x ∧ D 0 = nablaJ J x v ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        (∀ X, P t (A t X) = J (γ t) (P t X)) ∧
        (∀ X, P t (D t X) = nablaJ J (γ t) (P t v) (P t X)) ∧
        (∀ X Y, ⟪A t X,Y⟫ = ⟪J (γ t) (P t X),P t Y⟫) ∧
        (∀ X Y, ⟪D t X,Y⟫ = ⟪nablaJ J (γ t) (P t v) (P t X),P t Y⟫) ∧
        (∀ X, A t (A t X) = -X) ∧ (∀ X, ‖A t X‖ = ‖X‖) := by
  obtain ⟨A,hA⟩ := pull_along hP (fun t => J (γ t))
  obtain ⟨D,hD⟩ := pull_along hP (fun t => nablaJ J (γ t) (P t v))
  have hz : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have ha {p q:M} (X : TangentSpace I₀ p) (Y : TangentSpace I₀ q)
      (hp:p=q) (he:X=Y) : J p X = J q Y := by subst q;rw [he]
  have hd {p q:M} (V X : TangentSpace I₀ p) (W Y : TangentSpace I₀ q)
      (hp:p=q) (hv:V=W) (he:X=Y) : nablaJ J p V X = nablaJ J q W Y := by
    subst q;rw [hv,he]
  refine ⟨A,D,?_,?_,?_⟩
  · ext X
    exact (h0 _).symm.trans (((hA 0 hz).1 X).trans (ha _ _ hx (h0 X)))
  · ext X
    exact (h0 _).symm.trans (((hD 0 hz).1 X).trans (hd _ _ _ _ hx (h0 v) (h0 X)))
  · intro t ht
    obtain ⟨h1,h2⟩ := hA t ht
    obtain ⟨h3,h4⟩ := hD t ht
    refine ⟨h1,h3,h2,h4,fun X => ?_, fun X => ?_⟩
    · obtain ⟨U,hU⟩ := (hP t ht).1
      apply U.injective
      rw [← hU,← hU,h1,h1,hJ.2,map_neg]
    · rw [← hP.norm ht (A t X),h1,ho,hP.norm ht]

end MAKH.GeoPath
