module

public import MAKH.MaxBasePairs
public import MAKH.GeoTripleCoord

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

/-- Covariant derivative of J in the chart centered at each tangent space. -/
def nablaJ (J : EndField E M) (x : M) : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ]
    TangentSpace I₀ x :=
  (Chart.covJMap (chartGamma E x) (inFrame J x) (chartAt E x x) : E →L[ℝ] E →L[ℝ] E)

theorem nablaJ_chart (J : EndField E M) (hJ : IsComplexField J) (p : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (X Y : E) :
    let q := (extChartAt I₀ p).symm z
    nablaJ J q (chartTangent p z X) (chartTangent p z Y) =
      chartTangent p z (Chart.covJ (Chart.christoffel (chartMetric p) z) (inFrame J p) z X Y) := by
  intro q
  let A := fderiv ℝ (changeChart E p q) z
  let w := changeChart E p q z
  let B := Chart.covJ (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  let C := Chart.covJ (Chart.christoffel (chartMetric q) w) (inFrame J q) w
  have h : A (B X Y) = C (A X) (A Y) := covJ_change J hJ p q z hz (mem_chart_source E q) X Y
  have he (u) : A u = (chartTangent p z u : E) := change_center_fderiv p z hz u
  simp only [he] at h
  exact h.symm

theorem smoothTriple_nablaJ (J : EndField E M) (hJ : IsComplexField J) :
    SmoothTriple E (fun x V X Y => ⟪nablaJ J x V X,Y⟫) := by
  intro p v hv
  let D (z : E) := Chart.covJMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  have hg := chartMetric_isChartMetric (E:=E) p
  have hd' : ContDiffOn ℝ ∞ D (extChartAt I₀ p).target := by
    apply contDiffOn_clm_apply.mpr
    intro X
    apply contDiffOn_clm_apply.mpr
    intro Y
    rw [hg.1.contDiffOn_iff]
    intro z hv
    have hΓ := hg.1.contDiffOn_iff.mp hg.christoffel_smooth hv
    have hj := hg.1.contDiffOn_iff.mp (hJ.1 p) hv
    have hx := contDiffAt_const (𝕜:=ℝ) (x:=z) (c:=X) (n:=∞)
    have hy := contDiffAt_const (𝕜:=ℝ) (x:=z) (c:=Y) (n:=∞)
    exact ((((hj.fderiv_right (m:=∞) (by simp)).clm_apply hx).clm_apply hy).add
      ((hΓ.clm_apply hx).clm_apply (hj.clm_apply hy))).sub
      (hj.clm_apply ((hΓ.clm_apply hx).clm_apply hy))
  have hd := hg.1.contDiffOn_iff.mp hd' hv
  have hc : ContDiffAt ℝ 1 (fun t : E × E × E × E =>
      chartMetric p t.1 (D t.1 t.2.1 t.2.2.1) t.2.2.2) v :=
    ((((hg.smoothAt hv).comp v contDiffAt_fst).clm_apply
      (((hd.comp v contDiffAt_fst).clm_apply contDiffAt_snd.fst).clm_apply
        contDiffAt_snd.snd.fst)).clm_apply contDiffAt_snd.snd.snd).of_le (by simp)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hg.1.mem_nhds hv)] with t ht
  dsimp only [inTripleChart]
  rw [nablaJ_chart J hJ p _ ht,chartMetric_apply]
  rfl

end MAKH.GeoPath

