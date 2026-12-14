module

public import MAKH.GeoPathContact
public import MAKH.AlmostChange

@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped Manifold ContDiff
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
theorem change_center_fderiv (p : M) (z : E) (hz : z ∈ (extChartAt I₀ p).target) (X : E) :
    let q := (extChartAt I₀ p).symm z
    fderiv ℝ (changeChart E p q) z X = (chartTangent p z X : E) := by
  intro q
  have h := tangent_change p q hz (mem_chart_source E q) X
  have he := mfderivWithin_range_extChartAt_symm (I:=I₀) (x:=q)
  rw [mfderivWithin_of_mem_nhds (by simp [mfld_simps])] at he
  have hi (Y : E) : (chartTangent q (changeChart E p q z) Y : E) = Y :=
    DFunLike.congr_fun he Y
  rw [hi] at h
  exact h

set_option maxHeartbeats 900000 in
theorem covJ_change (J : EndField E M) (hJ : IsComplexField J) (p q : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (hq : (extChartAt I₀ p).symm z ∈ (chartAt E q).source)
    (X Y : E) :
    let A := fderiv ℝ (changeChart E p q) z
    let w := changeChart E p q z
    A (Chart.covJ (Chart.christoffel (chartMetric p) z) (inFrame J p) z X Y) =
      Chart.covJ (Chart.christoffel (chartMetric q) w) (inFrame J q) w (A X) (A Y) := by
  have hsm (x : M) (t : E) (ht : t ∈ (extChartAt I₀ x).target) :
      DifferentiableAt ℝ (inFrame J x) t := by
    have ho : IsOpen (extChartAt I₀ x).target := by
      simpa [mfld_simps] using (chartAt E x).open_target
    exact (ho.contDiffOn_iff.mp (hJ.1 x) ht).differentiableAt (by simp)
  have hs : Function.Surjective (fderiv ℝ (changeChart E p q) z) :=
    LinearMap.surjective_of_injective (f:=(fderiv ℝ (changeChart E p q) z).toLinearMap)
      (change_injective p q hz hq)
  have ht := change_target p q hq
  refine Chart.covJ_transition (chartMetric_isChartMetric p) (chartMetric_isChartMetric q)
    hz ht ((change_smooth p q hz hq).of_le (by simp)) hs ?_
    (hsm p z hz) (hsm q _ ht) ?_ X Y
  · filter_upwards [change_near p q hz hq] with t h
    exact change_form p q h.1 h.2 (fun x => innerSL ℝ (E:=TangentSpace I₀ x))
  · exact (change_near p q hz hq).mono fun _ h => change_intertwines p q h.1 h.2 J

/-- The actual bilinear drift, not just its diagonal, transforms as a tensor
under transition to the chart centered at the same point. -/
theorem driftMap_chart (J : EndField E M) (hJ : IsComplexField J) (p : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (X Y : E) :
    let q := (extChartAt I₀ p).symm z
    Chart.driftMap (chartGamma E q) (inFrame J q) (chartAt E q q)
        (chartTangent p z X) (chartTangent p z Y) =
      chartTangent p z (Chart.driftMap (Chart.christoffel (chartMetric p) z) (inFrame J p) z X Y) := by
  intro q
  let A := fderiv ℝ (changeChart E p q) z
  let w := changeChart E p q z
  let B := Chart.covJ (Chart.christoffel (chartMetric p) z) (inFrame J p) z
  let C := Chart.covJ (Chart.christoffel (chartMetric q) w) (inFrame J q) w
  have hc (u v) : A (B u v) = C (A u) (A v) := covJ_change J hJ p q z hz (mem_chart_source E q) u v
  have hi (u) : A (inFrame J p z u) = inFrame J q w (A u) :=
    change_intertwines p q hz (mem_chart_source E q) J u
  have he (u) : A u = (chartTangent p z u : E) := change_center_fderiv p z hz u
  have hh : A (B (inFrame J p z X) Y - B X (inFrame J p z Y)) =
      C (inFrame J q w (A X)) (A Y) - C (A X) (inFrame J q w (A Y)) := by
    rw [map_sub,hc,hc,hi,hi]
  simp only [he] at hh
  exact hh.symm

theorem drift_chart (J : EndField E M) (hJ : IsComplexField J) (p : M) (z : E)
    (hz : z ∈ (extChartAt I₀ p).target) (X : E) :
    let q := (extChartAt I₀ p).symm z
    Chart.drift (chartGamma E q) (inFrame J q) (chartAt E q q) (chartTangent p z X) =
      chartTangent p z (Chart.drift (Chart.christoffel (chartMetric p) z) (inFrame J p) z X) :=
  driftMap_chart J hJ p z hz X X

end MAKH.GeoPath
