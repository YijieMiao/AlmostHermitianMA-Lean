module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment

@[expose] public section

/-! Compact normal radius for the MA comparison.  Everything is constructed
from the exponential of the Levi-Civita connection of the given metric. -/

noncomputable section

open Bundle Manifold TauCeti.Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A common *closed* disc bundle of initial data in the smooth domain
of exp, with no smoothness assumption on a family of geodesics. -/
theorem uniform_exp [CompactSpace M] :
    ∃ r : ℝ, 0 < r ∧ ∀ z : TangentBundle I M, ‖z.2‖ ≤ r →
      ContMDiffAt I.tangent I ∞ (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2) z := by
  obtain ⟨r,hr,hn,_⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I) (M:=M)
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  have h : z.2 ∈ expDomain I M z.proj :=
    (hn z.proj).subset_expDomain
      (mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hr)))
  exact contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds h)

end MAKH.GeoPath
