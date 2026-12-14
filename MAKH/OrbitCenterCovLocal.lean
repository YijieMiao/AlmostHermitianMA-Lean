module

public import MAKH.OrbitCenterBounds
public import MAKH.GeoPathHessian

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]


open CovariantDerivative
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
variable {e : AtlasFrame I M} {S : Set M} {x : M}

omit [I.Boundaryless] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M => TangentSpace I x] in
theorem atlas_section (he : AtlasSmooth e S) (hx : x ∈ S) (v : FrameSpace E) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y,e y v⟩ : TangentBundle I M)) x :=
  (he x hx v).comp x (contMDiffAt_id.prodMk contMDiffAt_const)

omit [I.Boundaryless] in
def connectionMap (he : AtlasSmooth e S) (hx : x ∈ S) :
    FrameSpace E →ₗ[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun v := leviCivitaConnection I M (fun y => e y v) x
  map_add' v w := by
    have h := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add
      ((atlas_section he hx v).mdifferentiableAt (by simp))
      ((atlas_section he hx w).mdifferentiableAt (by simp)) (mem_univ x)
    simpa only [map_add,Pi.add_def] using h
  map_smul' r v := by
    have h := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const r
      ((atlas_section he hx v).mdifferentiableAt (by simp)) (mem_univ x)
    simpa only [map_smul,Pi.smul_def,RingHom.id_apply] using h

def connectionWeight (e : AtlasFrame I M) (x : M) :=
  let b := stdOrthonormalBasis ℝ (FrameSpace E)
  ∑ i, ∑ j, ‖leviCivitaConnection I M (fun y => e y (b i)) x (e x (b j))‖

omit [I.Boundaryless] in
theorem weight_cont (he : AtlasSmooth e S) (ho : IsOpen S) :
    ContinuousOn (connectionWeight e) S := by
  let b := stdOrthonormalBasis ℝ (FrameSpace E)
  have hs (v : FrameSpace E) :
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y,e y v⟩ : TangentBundle I M)) S :=
    fun _ hy => (atlas_section he hy v).contMDiffWithinAt
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  have hcov := contMDiffOn_leviCivitaConnection (I:=I) (n:=∞) (m:=∞) (k:=∞)
    ho (by simp) (by simp) (by simpa using hs (b i))
  have hh := hcov.clm_bundle_apply (hs (b j))
  have hv := ContMDiffOn.inner_bundle (IB:=I) (F:=E) (E:=fun y : M => TangentSpace I y)
    (b:=id) hh hh
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using hv.continuousOn.sqrt

omit [I.Boundaryless] in
theorem connection_bound (he : AtlasSmooth e S) (hx : x ∈ S)
    (X : TangentSpace I x) (v : FrameSpace E) (hX : ‖X‖ = 1) (hv : ‖v‖ = 1) :
    ‖leviCivitaConnection I M (fun y => e y v) x X‖ ≤ connectionWeight e x := by
  let b := stdOrthonormalBasis ℝ (FrameSpace E)
  have hsum (L : FrameSpace E →ₗ[ℝ] TangentSpace I x) (u : FrameSpace E) (hu : ‖u‖ = 1) :
      ‖L u‖ ≤ ∑ i, ‖L (b i)‖ := by
    conv_lhs => rw [← b.sum_repr' u,map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [map_smul,norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa [hu,b.norm_eq_one] using norm_inner_le_norm (𝕜:=ℝ) (b i) u
  let L := connectionMap he hx
  let T : FrameSpace E →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w => L w X
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine (hsum T v hv).trans
    (Finset.sum_le_sum ?_)
  intro i _
  have h := hsum ((L (b i)).toLinearMap.comp (e x).toLinearEquiv.toLinearMap)
    ((e x).symm X) (by simpa using hX)
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply] at h
  exact h

theorem based_cov (he : AtlasSmooth e S) (hx : x ∈ S)
    (X Z : TangentSpace I x) (hX : ‖X‖ = 1) (hZ : ‖Z‖ = 1) :
    ‖alongCurve (leviCivitaConnection I M) (maximalGeodesic I M x X)
      (fun t : ℝ => based e x (t • X) Z) 0‖ ≤ connectionWeight e x := by
  let γ := maximalGeodesic I M x X
  let v := (e x).symm Z
  have hs : (fun t : ℝ => based e x (t • X) Z) = (fun t => e (γ t) v) := by
    funext t
    exact congrArg (fun y => (show E from e y v)) (riemannianExp_smul x X t)
  have hg : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
    (GeoPath.geodesic_smooth X).mdifferentiableAt (by simp)
  have h0 : γ 0 = x := maximalGeodesic_zero _ _
  have hV : curveVelocity I γ 0 = X := curveVelocity_maximalGeodesic_zero _ _
  have hv : ‖curveVelocity I γ 0‖ = 1 := by
    have heq (y : M) (V : TangentSpace I y) (hy : y = x) (h : V = X) : ‖V‖ = 1 := by
      subst y; subst V; exact hX
    exact heq _ _ h0 hV
  have hh : γ 0 ∈ S := h0.symm ▸ hx
  rw [hs,alongCurve_pullback _ γ (fun y => e y v) (hasMFDerivAt_curveVelocity hg)
    ((atlas_section he hh v).mdifferentiableAt (by simp))]
  exact (connection_bound he hh _ _ hv (by simpa [v] using hZ)).trans_eq
    (congrArg (connectionWeight e) h0)

end MAKH.OrbitCenter
