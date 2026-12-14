module

public import MAKH.GeoPathSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel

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


/-- A parallel orthogonal trivialization along the closed unit interval.
The fields are smooth across both ends, so ordinary derivatives suffice. -/
def Transport {x : M} (γ : ℝ → M)
    (P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (γ t)) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1,
    (∃ U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (γ t), ∀ Z, P t Z = U Z) ∧
    ∀ Z, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (γ s) (P s Z)) t ∧
      alongCurve (leviCivitaConnection I M) γ (fun s ↦ P s Z) t = 0

theorem segment_transport (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {x y : M} (hxy : dist x y < r) :
    ∃ P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t),
      Transport (x:=x) (I:=I) (segment I r x y) P ∧
      (∀ Z, P 0 Z = Z) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      P t (riemannianLog I M x (ball 0 r) y) = curveVelocity I (segment I r x y) t := by
  let v := riemannianLog I M x (ball 0 r) y
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ ball (0 : TangentSpace I x) r :=
    fun _ ht ↦ (hn x).smul_mem (log_mem hn hxy) ht.1 ht.2
  have he : segment I r x y = (fun t : ℝ ↦ riemannianExp I M x (t • v)) :=
    (funext (riemannianExp_smul x v)).symm
  rw [he]
  refine ⟨(hn x).radialParallelLinearMap b v zero_le_one hseg, ?_,
    (hn x).radialParallelLinearMap_apply_zero b v zero_le_one hseg,
    fun _ ht ↦ (hn x).radialParallelLinearMap_radial b v zero_lt_one hseg
      (left_mem_Icc.mpr zero_le_one) ht⟩
  intro t ht
  refine ⟨⟨(hn x).radialParallelIsometry b v zero_lt_one hseg
      (left_mem_Icc.mpr zero_le_one) ht, fun Z ↦ ?_⟩, fun Z ↦ ⟨?_, ?_⟩⟩
  · exact ((hn x).radialParallelIsometry_apply b v zero_lt_one hseg
      (left_mem_Icc.mpr zero_le_one) ht Z).symm
  · exact (hn x).contMDiffAt_radialParallelLinearMap_apply b v zero_le_one hseg Z
      (hseg t ht)
  · simp only [IsNormalDomain.radialParallelLinearMap_apply]
    exact (hn x).alongCurve_radialParallel_eq_zero b v zero_le_one hseg Z ht

end MAKH.GeoPath
