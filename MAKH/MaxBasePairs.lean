module

public import MAKH.MaxBaseDriftNorm
public import MAKH.GeoPathScalarCoord

@[expose] public section
noncomputable section
open Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

theorem smoothPair_j (J : EndField E M) (hJ : IsComplexField J) :
    SmoothPair E (fun x X Y => inner ℝ (J x X) Y) := by
  intro p v hv
  have hg := chartMetric_isChartMetric (E:=E) p
  have hj := hg.1.contDiffOn_iff.mp (hJ.1 p) hv
  have hc : ContDiffAt ℝ 1 (fun t : E × E × E =>
      chartMetric p t.1 (inFrame J p t.1 t.2.1) t.2.2) v :=
    ((((hg.smoothAt hv).comp v contDiffAt_fst).clm_apply
      ((hj.comp v contDiffAt_fst).clm_apply contDiffAt_snd.fst)).clm_apply
        contDiffAt_snd.snd).of_le (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hg.1.mem_nhds hv)] with t ht
  rw [chartMetric_apply,frame_intertwines J p ht]
  rfl

theorem smoothPair_raw (J : EndField E M) (hJ : IsComplexField J) :
    SmoothPair E (fun x X Y => inner ℝ (TwoPoint.raw J x X X) Y) := by
  intro p v hv
  have hg := chartMetric_isChartMetric (E:=E) p
  let D (z : E) := Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  have hd : ContDiffAt ℝ ∞ D v.1 := hg.1.contDiffOn_iff.mp (driftMap_smooth J hJ p) hv
  have hc : ContDiffAt ℝ 1 (fun t : E × E × E =>
      chartMetric p t.1 (D t.1 t.2.1 t.2.1) t.2.2) v :=
    ((((hg.smoothAt hv).comp v contDiffAt_fst).clm_apply
      (((hd.comp v contDiffAt_fst).clm_apply contDiffAt_snd.fst).clm_apply
        contDiffAt_snd.fst)).clm_apply contDiffAt_snd.snd).of_le (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hg.1.mem_nhds hv)] with t ht
  change inner ℝ (TwoPoint.raw J ((extChartAt I₀ p).symm t.1)
    (chartTangent p t.1 t.2.1) (chartTangent p t.1 t.2.1)) (chartTangent p t.1 t.2.2) = _
  have he := driftMap_chart J hJ p t.1 ht t.2.1 t.2.1
  dsimp only at he
  unfold TwoPoint.raw
  rw [he,chartMetric_apply]

end MAKH.GeoPath
