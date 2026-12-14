module

public import MAKH.AccelOrbit
public import MAKH.GeoPathBlocks
public import TauCeti.Geometry.Manifold.VectorBundle.Translate
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- Initial vertical velocity of the paper's lifted line with parallel
transport in the moving centre. -/
theorem lifted_affine {x : M} {X : TangentSpace I₀ x}
    {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hF : Accel.Radial (x:=x) X F) (v H : TangentSpace I₀ x) :
    let a := maximalGeodesic I₀ M x X
    let w := fun s => F s (v + s • H)
    ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞ (fun s => TotalSpace.mk' E (a s) (w s)) 0 ∧
    a 0 = x ∧ curveVelocity I₀ a 0 = X ∧ w 0 = v ∧
      alongCurve (leviCivitaConnection I₀ M) a w 0 = H := by
  intro a w
  obtain ⟨hv,hv0⟩ := hF.2.self_of_nhds v
  obtain ⟨hh,_⟩ := hF.2.self_of_nhds H
  have hH : ContMDiffAt 𝓘(ℝ) (I₀).tangent ∞
      (fun s => TotalSpace.mk' E (a s) (s • F s H)) 0 :=
    contMDiffAt_id.smul_totalSpace hh
  have he : w = (fun s => F s v + s • F s H) := by
    funext s
    rw [show w s = F s (v+s • H) from rfl,map_add,map_smul]
  refine ⟨?_,maximalGeodesic_zero _ _,curveVelocity_maximalGeodesic_zero _ _,?_,?_⟩
  · rw [he]
    exact hv.add_sectionAlong hH
  · unfold w
    rw [zero_smul,add_zero,hF.1]
  · have hb := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (a 0)
    have hd := differentiableAt_sectionCoord a (fun s => F s v)
      (hv.mdifferentiableAt (by simp)) hb
    have hd' := differentiableAt_sectionCoord a (fun s => s • F s H)
      (hH.mdifferentiableAt (by simp)) hb
    have hdH := differentiableAt_sectionCoord a (fun s => F s H)
      (hh.mdifferentiableAt (by simp)) hb
    rw [he,alongCurve_add _ _ _ _ hd hd',alongCurve_smul _ _ _ (fun s => s)
      (differentiableAt_id (𝕜:=ℝ)) hdH,zero_smul,add_zero,(hasDerivAt_id' (0:ℝ)).deriv,one_smul]
    unfold a
    rw [hv0,zero_add,hF.1]

end MAKH.Orbit


