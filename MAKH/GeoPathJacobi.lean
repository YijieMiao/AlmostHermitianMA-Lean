module

public import MAKH.GeoPathSegment
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic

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


variable (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
  {a b : ℝ → M} {s : ℝ}

include hn

/-- Arbitrary endpoint curves determine a two-parameter family of maximal geodesics. -/
theorem variation_smooth (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r)
    {t : ℝ} (ht : t ∈ geodesicInterval I M (a s)
      (riemannianLog I M (a s) (ball 0 r) (b s))) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z : ℝ × ℝ ↦ segment I r (a z.1) (b z.1) z.2) (s,t) := by
  let σ : ℝ → TangentBundle I M := fun q ↦ lift I r (a q,b q)
  have hσ : ContMDiffAt 𝓘(ℝ) I.tangent ∞ σ s :=
    (lift_smooth hn hxy).comp s (ha.prodMk hb)
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Prod.fst (s,t) :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ Prod.snd (s,t) :=
    (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
  change t ∈ geodesicInterval I M (σ s).proj (σ s).2 at ht
  exact ((contMDiffOn_maximalGeodesic (I:=I) (M:=M)).contMDiffAt
    (isOpen_setOfPred_mem_geodesicInterval.mem_nhds ht)).comp (s,t)
    ((hσ.comp (s,t) hfst).prodMk hsnd)

/-- The variation field satisfies the Jacobi equation on an open interval
containing the closed unit interval, including both moving endpoints. -/
theorem variation_jacobi (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r) :
    IsJacobiFieldOn I (segment I r (a s) (b s))
      (fun t ↦ curveVelocity I (fun q ↦ segment I r (a q) (b q) t) s)
      (geodesicInterval I M (a s) (riemannianLog I M (a s) (ball 0 r) (b s))) := by
  apply isJacobiFieldOn_curveVelocity_fst (F:=fun q ↦ segment I r (a q) (b q))
    (u:=s) isOpen_geodesicInterval
  · exact fun _ ht ↦ (variation_smooth hn ha hb hxy ht).of_le (by simp)
  intro t ht
  let σ : ℝ → TangentBundle I M := fun q ↦ lift I r (a q,b q)
  have hσ' : ContMDiffAt 𝓘(ℝ) I.tangent ∞ σ s := (lift_smooth hn hxy).comp s (ha.prodMk hb)
  have hσ := hσ'.continuousAt
  have h : ContinuousAt (fun q ↦ (σ q,t)) s := hσ.prodMk_nhds continuousAt_const
  change t ∈ geodesicInterval I M (σ s).proj (σ s).2 at ht
  filter_upwards [h.eventually (isOpen_setOfPred_mem_geodesicInterval.mem_nhds ht)]
    with q hq
  exact acceleration_maximalGeodesic_eq_zero hq

end MAKH.GeoPath
