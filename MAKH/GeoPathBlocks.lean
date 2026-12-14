module

public import MAKH.GeoPathExp
public import MAKH.GeoPathParallel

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

omit [IsRiemannianManifold I M] in
theorem radial_transport (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {x : M} (v : TangentSpace I x) (hv : ‖v‖ < r) :
    ∃ P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (maximalGeodesic I M x v t),
      Transport (x:=x) (I:=I) (maximalGeodesic I M x v) P ∧ (∀ Z, P 0 Z = Z) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ ball (0 : TangentSpace I x) r :=
    fun _ ht ↦ (hn x).smul_mem (mem_ball_zero_iff.mpr hv) ht.1 ht.2
  have he : maximalGeodesic I M x v = (fun t : ℝ ↦ riemannianExp I M x (t • v)) :=
    (funext (riemannianExp_smul x v)).symm
  rw [he]
  refine ⟨(hn x).radialParallelLinearMap b v zero_le_one hseg, ?_,
    (hn x).radialParallelLinearMap_apply_zero b v zero_le_one hseg⟩
  intro t ht
  refine ⟨⟨(hn x).radialParallelIsometry b v zero_lt_one hseg
      (left_mem_Icc.mpr zero_le_one) ht, fun Z ↦ ?_⟩, fun Z ↦ ⟨?_, ?_⟩⟩
  · exact ((hn x).radialParallelIsometry_apply b v zero_lt_one hseg
      (left_mem_Icc.mpr zero_le_one) ht Z).symm
  · exact (hn x).contMDiffAt_radialParallelLinearMap_apply b v zero_le_one hseg Z
      (hseg t ht)
  · simp only [IsNormalDomain.radialParallelLinearMap_apply]
    exact (hn x).alongCurve_radialParallel_eq_zero b v zero_le_one hseg Z ht

omit [IsRiemannianManifold I M] in
theorem block_error (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {K : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K)
    {a : ℝ → M} {v : ∀ s, TangentSpace I (a s)}
    (hv : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0)
    (hr : ‖v 0‖ < r) (hs : K*‖v 0‖^2 ≤ 1/4)
    {P : ∀ t, TangentSpace I (a 0) →ₗ[ℝ] TangentSpace I
      (maximalGeodesic I M (a 0) (v 0) t)}
    (hP : Transport (I:=I) (x:=a 0) (maximalGeodesic I M (a 0) (v 0)) P)
    (h0 : ∀ Z, P 0 Z = Z) :
    let X := curveVelocity I a 0
    let Y := alongCurve (leviCivitaConnection I M) a v 0
    ‖curveVelocity I (fun s ↦ maximalGeodesic I M (a s) (v s) 1) 0 - P 1 (X + Y)‖ ≤
      8*K*‖v 0‖^2*(‖X‖ + ‖Y‖) := by
  intro X Y
  have hsub : Icc (0:ℝ) 1 ⊆ geodesicInterval I M (a 0) (v 0) :=
    fun _ ht ↦ (hn _).mem_geodesicInterval (mem_ball_zero_iff.mpr hr) ht.1 ht.2
  refine initial_error hP isOpen_geodesicInterval hsub (lifted_jacobi hv) hc hK hs
    (fun _ ht ↦ norm_curveVelocity_maximalGeodesic (hsub ht)) (X:=X) (Y:=Y) ?_ ?_
  · apply Eq.trans _ (h0 X).symm
    exact congrArg (fun c : ℝ → M ↦ (curveVelocity I c 0 : E))
      (show (fun s ↦ maximalGeodesic I M (a s) (v s) 0) = a from
        funext fun s ↦ maximalGeodesic_zero (a s) (v s))
  · exact (lifted_initial hv).trans (h0 _).symm


/-- Uniform first-order differential of the exponential in the horizontal
and vertical directions, written as velocities along an arbitrary smooth
lift in TM. The same parallel transport works for every lift with the same
initial data. The estimate includes the zero section. -/
theorem uniform_blocks [CompactSpace M] :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
    (∀ x : M, ∀ v : TangentSpace I x, ‖v‖ < ρ →
      ∃ P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (maximalGeodesic I M x v t),
        Transport (x:=x) (I:=I) (maximalGeodesic I M x v) P ∧ (∀ Z, P 0 Z = Z)) ∧
    ∀ (a : ℝ → M) (v : ∀ s, TangentSpace I (a s)), ‖v 0‖ < ρ →
      ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0 →
      ∀ P : ∀ t, TangentSpace I (a 0) →ₗ[ℝ] TangentSpace I
        (maximalGeodesic I M (a 0) (v 0) t),
      Transport (I:=I) (x:=a 0) (maximalGeodesic I M (a 0) (v 0)) P →
      (∀ Z, P 0 Z = Z) →
      let X := curveVelocity I a 0
      let Y := alongCurve (leviCivitaConnection I M) a v 0
      let Z : TangentSpace I (riemannianExp I M (a 0) (v 0)) := P 1 (X + Y)
      ‖curveVelocity I (fun s ↦ riemannianExp I M (a s) (v s)) 0 - Z‖ ≤
        C*‖v 0‖^2*(‖X‖ + ‖Y‖) := by
  obtain ⟨K,hK,hc⟩ := curvature_bound (I:=I) (M:=M)
  obtain ⟨r,hr,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  have ht : ContinuousAt (fun t : ℝ ↦ K*t^2) 0 := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (show K*(0:ℝ)^2 < 1/4 by norm_num)))
  refine ⟨8*K,min r δ,by positivity,lt_min hr hδ,
    fun x v hv ↦ radial_transport hn v (lt_min_iff.mp hv).1,?_⟩
  intro a v hr' hv P hP h0
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hr'
  have hs : K*‖v 0‖^2 < 1/4 := hd (mem_ball_zero_iff.mpr (by simpa using hb))
  intro X Y Z
  have he : (fun s ↦ riemannianExp I M (a s) (v s)) =
      (fun s ↦ maximalGeodesic I M (a s) (v s) 1) :=
    funext fun s ↦ riemannianExp_def (a s) (v s)
  let f (c : ℝ → M) : ℝ :=
    let W : TangentSpace I (c 0) := P 1 (X+Y)
    ‖curveVelocity I c 0 - W‖
  exact (congrArg f he).trans_le (block_error hn hc hK.le hv ha hs.le hP h0)

end MAKH.GeoPath
