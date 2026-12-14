module

public import MAKH.GeoPathInitial
public import MAKH.GeoPathJacobi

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

variable {a : ℝ → M} {v : ∀ s, TangentSpace I (a s)}

omit [IsRiemannianManifold I M] in
theorem lifted_smooth (hv : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0)
    {t : ℝ} (ht : t ∈ geodesicInterval I M (a 0) (v 0)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z : ℝ × ℝ ↦ maximalGeodesic I M (a z.1) (v z.1) z.2) ((0:ℝ),t) := by
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Prod.fst ((0:ℝ),t) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Prod.snd ((0:ℝ),t) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
  let σ : ℝ → TangentBundle I M := fun s ↦ TotalSpace.mk' E (a s) (v s)
  change t ∈ geodesicInterval I M (σ 0).proj (σ 0).2 at ht
  exact ((contMDiffOn_maximalGeodesic (I:=I) (M:=M)).contMDiffAt
    (isOpen_setOfPred_mem_geodesicInterval.mem_nhds
      ht)).comp ((0:ℝ),t)
    ((hv.comp ((0:ℝ),t) hfst).prodMk hsnd)

omit [IsRiemannianManifold I M] in
theorem lifted_jacobi (hv : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0) :
    IsJacobiFieldOn I (maximalGeodesic I M (a 0) (v 0))
      (fun t ↦ curveVelocity I (fun s ↦ maximalGeodesic I M (a s) (v s) t) 0)
      (geodesicInterval I M (a 0) (v 0)) := by
  apply isJacobiFieldOn_curveVelocity_fst (F:=fun s ↦ maximalGeodesic I M (a s) (v s))
    (u:=0) isOpen_geodesicInterval
  · exact fun _ ht ↦ (lifted_smooth hv ht).of_le (by simp)
  intro t ht
  let σ : ℝ → TangentBundle I M := fun s ↦ TotalSpace.mk' E (a s) (v s)
  have h : ContinuousAt (fun s ↦ (σ s,t)) 0 :=
    hv.continuousAt.prodMk_nhds continuousAt_const
  change t ∈ geodesicInterval I M (σ 0).proj (σ 0).2 at ht
  filter_upwards [h.eventually (isOpen_setOfPred_mem_geodesicInterval.mem_nhds ht)]
    with s hs
  exact acceleration_maximalGeodesic_eq_zero hs

omit [IsRiemannianManifold I M] in
theorem lifted_initial (hv : ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (a s) (v s)) 0) :
    alongCurve (leviCivitaConnection I M) (maximalGeodesic I M (a 0) (v 0))
      (fun t ↦ curveVelocity I (fun s ↦ maximalGeodesic I M (a s) (v s) t) 0) 0 =
    alongCurve (leviCivitaConnection I M) a v 0 := by
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n:=∞) (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  have hcomm := alongCurve_curveVelocity_comm _ htor
    (f:=fun s ↦ maximalGeodesic I M (a s) (v s)) (u:=0) (v:=0)
    ((lifted_smooth hv zero_mem_geodesicInterval).of_le
      (by rw [minSmoothness_of_isRCLikeNormedField]; simp))
  apply hcomm.trans
  exact eq_of_heq (alongCurve_congr_heq (leviCivitaConnection I M) (γ:=fun s ↦ maximalGeodesic I M (a s) (v s) 0) (fun s ↦ curveVelocity I (maximalGeodesic I M (a s) (v s)) 0) (δ:=a) (W:=v)
    (Eventually.of_forall fun _ ↦ maximalGeodesic_zero _ _)
    (Eventually.of_forall fun _ ↦ heq_of_eq (curveVelocity_maximalGeodesic_zero _ _)))

end MAKH.GeoPath
