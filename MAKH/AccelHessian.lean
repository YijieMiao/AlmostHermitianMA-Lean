module

public import MAKH.AccelResult
public import MAKH.TraceForwardJet
public import MAKH.OrbitTransportComparison
public import MAKH.OrbitTransportHessian
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Profile
open scoped RealInnerProductSpace
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment
open MAKH.Intrinsic MAKH.Strong
variable {φ : M → ℝ}

private theorem pair_local (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M) (q : E × E × E)
    (hq : q.1 ∈ (extChartAt I₀ p).target) :
    ContinuousAt (fun v : E × E × E =>
      Chart.realHessian (Chart.christoffel (chartMetric p) v.1)
        (localPotential E φ p) v.1 v.2.1 v.2.2) q := by
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt E p).open_target
  have hu : ContDiffAt ℝ 2 (localPotential E φ p) q.1 :=
    ho.contDiffOn_iff.mp (potential_smoothOn hφ p (by simp [mfld_simps])) hq
  have hg := chartMetric_isChartMetric (E:=E) p
  have hc : ContinuousAt (Chart.christoffel (chartMetric p) ∘ Prod.fst) q :=
    (hg.1.contDiffOn_iff.mp hg.christoffel_smooth hq).continuousAt.comp continuousAt_fst
  have h₁ : ContinuousAt (fderiv ℝ (localPotential E φ p) ∘ Prod.fst) q :=
    (hu.continuousAt_fderiv (by decide)).comp continuousAt_fst
  have h₂ : ContinuousAt (fderiv ℝ (fderiv ℝ (localPotential E φ p)) ∘ Prod.fst) q :=
    ((hu.fderiv_right (m:=1) le_rfl).continuousAt_fderiv (by decide)).comp continuousAt_fst
  have hX : ContinuousAt (fun v : E × E × E => v.2.1) q := continuousAt_snd.fst
  have hY : ContinuousAt (fun v : E × E × E => v.2.2) q := continuousAt_snd.snd
  exact ((h₂.clm_apply hX).clm_apply hY).sub (h₁.clm_apply ((hc.clm_apply hX).clm_apply hY))

private theorem pair_change (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M) {y : M}
    (hy : y ∈ (extChartAt I₀ p).source) (X Y : TangentSpace I₀ y) :
    let τ := trivializationAt E (TangentSpace I₀) p
    Chart.realHessian (Chart.christoffel (chartMetric p) (extChartAt I₀ p y)) (localPotential E φ p)
      (extChartAt I₀ p y) (τ (⟨y,X⟩ : TangentBundle I₀ M)).2 (τ (⟨y,Y⟩ : TangentBundle I₀ M)).2 =
      hessian I₀ φ y X Y := by
  intro τ
  have ht : y ∈ τ.baseSet := by simpa [τ] using hy
  have he (V : TangentSpace I₀ y) :
      chartTangent p (extChartAt I₀ p y) (τ (⟨y,V⟩ : TangentBundle I₀ M)).2 = V := by
    have hr := chart_recovers p hy V
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht] at hr
    exact hr
  rw [TraceForward.chart_hessian hφ p ((extChartAt I₀ p).map_source hy)]
  erw [he X,he Y]
  change hessian I₀ φ ((extChartAt I₀ p).symm (extChartAt I₀ p y)) X Y = _
  rw [(extChartAt I₀ p).left_inv hy]

/-- Continuity of the Levi-Civita Hessian on moving vectors in the tangent bundle. -/
theorem hessian_pair_cont
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {s : Set ℝ} {y : ℝ → M}
    {X Y : ∀ z, TangentSpace I₀ (y z)}
    (hX : ContinuousOn (fun z => (⟨y z,X z⟩ : TangentBundle I₀ M)) s)
    (hY : ContinuousOn (fun z => (⟨y z,Y z⟩ : TangentBundle I₀ M)) s) :
    ContinuousOn (fun z => hessian I₀ φ (y z) (X z) (Y z)) s := by
  intro a ha
  let p := y a
  let τ := trivializationAt E (TangentSpace I₀) p
  have hx := hX a ha
  have hy := hY a ha
  rw [FiberBundle.continuousWithinAt_totalSpace] at hx hy
  have hc : ContinuousWithinAt y s a := hx.1
  let c := fun z => (extChartAt I₀ p (y z),(τ (⟨y z,X z⟩ : TangentBundle I₀ M)).2,
    (τ (⟨y z,Y z⟩ : TangentBundle I₀ M)).2)
  have hc' : ContinuousWithinAt c s a :=
    ((continuousAt_extChartAt p).comp_continuousWithinAt hc).prodMk (hx.2.prodMk hy.2)
  have h := (pair_local hφ p (c a) (mem_extChartAt_target p)).comp_continuousWithinAt hc'
  refine h.congr_of_eventuallyEq_of_mem ?_ ha
  have ho : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
  filter_upwards [hc (ho.mem_nhds (mem_extChartAt_source p))] with z hz
  exact (pair_change hφ p hz (X z) (Y z)).symm

end MAKH.Accel
