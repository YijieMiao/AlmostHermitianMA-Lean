module

public import DiniEndpoint.ABDetProjection
public import DiniEndpoint.ABLLJet
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.AB.Cov
open MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


omit [IsRiemannianManifold I M]

/-- Local version of GeoPath.along_geodesic for the moving-frame entries. -/
theorem scalar_geodesic {φ : M → ℝ} {x : M} (hφ : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ y)
    (X : TangentSpace I x) :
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
  have hx : γ 0 = x := maximalGeodesic_zero _ _
  rw [← hx] at hφ
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hw := (contMDiffAt_mgradient (I:=I) (n:=∞)
    (by simpa using hφ.self_of_nhds : ContMDiffAt I 𝓘(ℝ) (∞ + 1) φ (γ 0))).mdifferentiableAt
      (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) 0 := hw.comp 0 hγ
  have hd : deriv (φ ∘ γ) =ᶠ[𝓝 0] (fun t ↦ inner ℝ (W t) (V t)) := by
    filter_upwards [ho.mem_nhds hz,hγ.continuousAt.eventually hφ] with t ht hf
    unfold W V
    rw [inner_mgradient]
    have hγ' := (hgeo.contMDiffAt_infty (ho.mem_nhds ht)).mdifferentiableAt (by simp)
    exact (hasDerivAt_comp_curve (hf.mdifferentiableAt (by simp))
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
    alongCurve_pullback _ γ (mgradient I φ) (hasMFDerivAt_curveVelocity hγ) hw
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



omit [I.Boundaryless] in
theorem hess_plus {x : M} (f g : Scalar I x) (X Y : Field I x) :
    (hess (f+g) X Y).val x = (hess f X Y).val x + (hess g X Y).val x := by
  have hv : (diff Y (f+g)).val =ᶠ[𝓝 x] (diff Y f + diff Y g).val := by
    filter_upwards [f.smooth,g.smooth] with y hf hg
    change mvfderiv I (f.val+g.val) y (Y.val y) = _
    rw [mvfderiv_add (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),add_apply]
    rfl
  rw [hess_eq,hess_eq,hess_eq,diff_congr X hv,diff_add,diff_add]
  ring

/-- Apply a real linear functional to a matrix curve before or after
differentiating twice. The scalar germ may include an additive constant. -/
theorem scalar_curve {x : M} (f : Scalar I x) (X : Field I x)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V} (ha : ContDiffAt ℝ ∞ A 0) (L : V →L[ℝ] ℝ) {c : ℝ}
    (he : (fun t => L (A t) - c) =ᶠ[𝓝 0] f.val ∘ maximalGeodesic I M x (X.val x)) :
    L (deriv A 0) = (diff X f).val x ∧ L (deriv (deriv A) 0) = (hess f X X).val x := by
  have he' : deriv (fun t => L (A t) - c) =ᶠ[𝓝 0] (fun t => L (deriv A t)) := by
    filter_upwards [(ha.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht
    exact ((L.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt one_ne_zero).hasDerivAt).sub_const c).deriv
  have hd : ContDiffAt ℝ 1 (deriv A) 0 := ha.derivWithin (by simp)
  have hdd := (L.hasFDerivAt.comp_hasDerivAt 0 (hd.differentiableAt one_ne_zero).hasDerivAt).deriv
  obtain ⟨h₁,h₂⟩ := scalar_geodesic f.smooth (X.val x)
  exact ⟨he'.self_of_nhds.symm.trans (he.deriv_eq.trans h₁),
    hdd.symm.trans (he'.deriv_eq.symm.trans (he.deriv.deriv_eq.trans h₂))⟩

end MAKH.AB.Cov
