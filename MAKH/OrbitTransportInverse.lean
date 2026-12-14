module

public import MAKH.OrbitTransportFamily

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- A continuous vector field along a varying endpoint can be brought back
to one fixed tangent space without choosing inverses continuously. -/
theorem continuous_inverse {s : Set ℝ} {x : M} {y : ℝ → M}
    {P : ∀ z, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (y z)}
    (hP : ∀ z ∈ s, ∃ U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (y z), ∀ X, P z X = U X)
    (hc : ∀ X, ContinuousOn (fun z => (⟨y z,P z X⟩ : TangentBundle I₀ M)) s)
    {W : ∀ z, TangentSpace I₀ (y z)}
    (hw : ContinuousOn (fun z => (⟨y z,W z⟩ : TangentBundle I₀ M)) s) :
    ∃ w : ℝ → TangentSpace I₀ x, ContinuousOn w s ∧
      ∀ z ∈ s, P z (w z) = W z ∧ ‖w z‖ = ‖W z‖ ∧
        ∀ X, ⟪X,w z⟫ = ⟪P z X,W z⟫ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
    (V:=fun x : M ↦ TangentSpace I₀ x)
  let e := stdOrthonormalBasis ℝ (TangentSpace I₀ x)
  let w := fun z => ∑ i, ⟪P z (e i),W z⟫ • e i
  refine ⟨w,?_,?_⟩
  · apply continuousOn_finsetSum
    intro i _
    exact (ContinuousOn.inner_bundle (F:=E) (E:=TangentSpace I₀) (b:=y)
      (v:=fun z => P z (e i)) (w:=W) (hc (e i)) hw).smul continuousOn_const
  · intro z hz
    obtain ⟨U,hU⟩ := hP z hz
    have hi X : ⟪X,U.symm (W z)⟫ = ⟪P z X,W z⟫ := by
      rw [← U.inner_map_map,U.apply_symm_apply,hU]
    have he : w z = U.symm (W z) := by
      unfold w
      simp only [← hi]
      exact e.sum_repr' _
    rw [he,hU,U.apply_symm_apply,U.symm.norm_map]
    exact ⟨rfl,rfl,hi⟩

end MAKH.Orbit
