module

public import MAKH.GeoPathDistance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


omit [IsRiemannianManifold I M]

/-- The derivative and second derivative in the moving-endpoint test are
the intrinsic differential and the Levi-Civita Hessian. -/
theorem along_geodesic {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    {x : M} (X : TangentSpace I x) :
    deriv (φ ∘ maximalGeodesic I M x X) 0 = mvfderiv I φ x X ∧
    deriv (deriv (φ ∘ maximalGeodesic I M x X)) 0 = hessian I φ x X X := by
  let γ := maximalGeodesic I M x X
  let S := geodesicInterval I M x X
  let V := curveVelocity I γ
  let W := fun t ↦ mgradient I φ (γ t)
  have ho : IsOpen S := isOpen_geodesicInterval
  have hz : (0:ℝ) ∈ S := zero_mem_geodesicInterval
  have hgeo : IsGeodesicCurveOn I γ S :=
    (isGeodesicCurveOnFrom_maximalGeodesic x X).isGeodesicCurveOn
  have hγ : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (geodesic_smooth X).mdifferentiableAt (by simp)
  have hvel : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) 0 := by
    have h := (hgeo.contMDiffOn_curveVelocityLiftWithin_infty.contMDiffAt
      (ho.mem_nhds hz)).mdifferentiableAt (by simp)
    apply h.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with t ht
    rw [curveVelocityLiftWithin_apply,curveVelocityWithin_of_mem_nhds (ho.mem_nhds ht)]
  have hw := mdifferentiable_mgradient hφ
  have hW : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) 0 := (hw _).comp 0 hγ
  have hd : deriv (φ ∘ γ) =ᶠ[𝓝 0] (fun t ↦ inner ℝ (W t) (V t)) := by
    filter_upwards [ho.mem_nhds hz] with t ht
    unfold W V
    rw [inner_mgradient]
    have hγ' := (hgeo.contMDiffAt_infty (ho.mem_nhds ht)).mdifferentiableAt (by simp)
    exact (hasDerivAt_comp_curve (hφ.contMDiffAt.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity hγ')).deriv
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0)
  have hdd := (isMetricCompatible_leviCivitaConnection (I:=I) (M:=M)).hasDerivAt_inner_alongCurve
    hγ (differentiableAt_sectionCoord γ W hW hmem)
      (differentiableAt_sectionCoord γ V hvel hmem)
  have hacc : alongCurve (leviCivitaConnection I M) γ V 0 = 0 := by
    unfold V
    rw [← acceleration_def]
    exact acceleration_maximalGeodesic_eq_zero hz
  have hp : alongCurve (leviCivitaConnection I M) γ W 0 =
      leviCivitaConnection I M (mgradient I φ) (γ 0) (V 0) :=
    alongCurve_pullback _ γ (mgradient I φ) (hasMFDerivAt_curveVelocity hγ) (hw _)
  rw [hacc,hp,inner_zero_right,add_zero,← hessian_def] at hdd
  have gx : γ 0 = x := maximalGeodesic_zero _ _
  have gv : V 0 = X := curveVelocity_maximalGeodesic_zero _ _
  have hev (z : M) (Z : TangentSpace I z) (h : z = x) (h' : Z = X) :
      inner ℝ (mgradient I φ z) Z = mvfderiv I φ x X ∧
      hessian I φ z Z Z = hessian I φ x X X := by
    subst z
    subst Z
    exact ⟨inner_mgradient _,rfl⟩
  obtain ⟨h₁,h₂⟩ := hev _ _ gx gv
  exact ⟨hd.self_of_nhds.trans h₁, hd.deriv_eq.trans (hdd.deriv.trans h₂)⟩

end MAKH.GeoPath
