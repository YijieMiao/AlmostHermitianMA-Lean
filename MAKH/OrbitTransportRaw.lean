module

public import MAKH.OrbitTransportTaylor

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath MAKH.Intrinsic Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}


/-- The bilinear drift tensor as a map of the intrinsic tangent spaces. -/
def rawMap (J : EndField E M) (x : M) : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ]
    TangentSpace I₀ x :=
  (Chart.driftMap (chartGamma E x) (inFrame J x) (chartAt E x x) : E →L[ℝ] E →L[ℝ] E)

omit [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem smoothTriple_raw (J : EndField E M) (hJ : IsComplexField J) :
    SmoothTriple E (fun x V X Y => ⟪rawMap J x V X,Y⟫) := by
  intro p v hv
  let D (z : E) := Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  have hg := chartMetric_isChartMetric (E:=E) p
  have hd : ContDiffAt ℝ ∞ D v.1 := hg.1.contDiffOn_iff.mp (driftMap_smooth J hJ p) hv
  have hc : ContDiffAt ℝ 1 (fun t : E × E × E × E =>
      chartMetric p t.1 (D t.1 t.2.1 t.2.2.1) t.2.2.2) v :=
    ((((hg.smoothAt hv).comp v contDiffAt_fst).clm_apply
      (((hd.comp v contDiffAt_fst).clm_apply contDiffAt_snd.fst).clm_apply
        contDiffAt_snd.snd.fst)).clm_apply contDiffAt_snd.snd.snd).of_le (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hg.1.mem_nhds hv)] with t ht
  dsimp only [inTripleChart]
  have he := driftMap_chart J hJ p t.1 ht t.2.1 t.2.2.1
  dsimp only at he
  unfold rawMap
  erw [he,chartMetric_apply]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

def pairedRaw (J : EndField E M) (y : M) (P : D →ₗ[ℝ] TangentSpace I₀ y)
    (Z : D) : D →L[ℝ] D →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ D (TangentSpace I₀ y) ℝ) (innerSL ℝ (P Z))).comp
    (((ContinuousLinearMap.compL ℝ D (TangentSpace I₀ y) (TangentSpace I₀ y)).flip
      P.toContinuousLinearMap).comp ((rawMap J y).comp P.toContinuousLinearMap))

omit [CompactSpace M] [IsRiemannianManifold I₀ M] in
theorem pairedRaw_apply (J : EndField E M) (y : M) (P : D →ₗ[ℝ] TangentSpace I₀ y)
    (Z V X : D) : pairedRaw J y P Z V X = ⟪rawMap J y (P V) (P X),P Z⟫ := by
  rw [real_inner_comm]
  rfl

end MAKH.Orbit


