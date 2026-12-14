module

public import MAKH.UnitaryScalar
public import MAKH.UnitaryConnection
public import MAKH.UnitaryTensor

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

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
private theorem scalar_metric_center (x : M) (U V : TangentSpace I₀ x) :
    chartMetric x (extChartAt I₀ x x) U V = ⟪U,V⟫ := by
  have h := (chartMetric_represents (E:=E) x).inner_self
    (FiberBundle.extend E U) (FiberBundle.extend E V)
  rwa [FiberBundle.extend_apply_self,FiberBundle.extend_apply_self] at h

/-- The derivative of the parallel-frame matrix entries of J is the
covariant derivative evaluated on the actual curve velocity. -/
theorem nablaJ_along (J : EndField E M) (hJ : IsComplexField J)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t)
    (W Z : ∀ s, TangentSpace I₀ (γ s))
    (hW : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t)
    (hZ : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (Z s)) t)
    (hW₀ : alongCurve (leviCivitaConnection I₀ M) γ W t = 0)
    (hZ₀ : alongCurve (leviCivitaConnection I₀ M) γ Z t = 0) :
    HasDerivAt (fun s => ⟪J (γ s) (W s), Z s⟫)
      ⟪nablaJ J (γ t) (curveVelocity I₀ γ t) (W t), Z t⟫ t := by
  let p := γ t
  let z := extChartAt I₀ p ∘ γ
  let X := sectionCoord ℝ (F:=E) γ W p
  let Y := sectionCoord ℝ (F:=E) γ Z p
  have hp : γ t ∈ (extChartAt I₀ p).source := mem_extChartAt_source _
  have hbase := base_coord_deriv p hp hγ
  have h₁ := parallel_coord_deriv p hp hγ W hW hW₀
  have h₂ := parallel_coord_deriv p hp hγ Z hZ hZ₀
  erw [continuousLinearMapAt_trivializationAt_self] at hbase
  erw [hbase.deriv, connection_center p] at h₁ h₂
  have hg := chartMetric_isChartMetric (E:=E) p
  have ht : z t ∈ (extChartAt I₀ p).target := (extChartAt I₀ p).map_source hp
  have hj := (hg.1.contDiffOn_iff.mp (hJ.1 p) ht).differentiableAt (by simp)
  have h := scalar_nabla_chart (z:=z) (X:=X) (Y:=Y) hg ht hj hbase h₁ h₂
  have hx : X t = W t := by unfold X;rw [sectionCoord_apply,continuousLinearMapAt_trivializationAt_self]
  have hy : Y t = Z t := by unfold Y;rw [sectionCoord_apply,continuousLinearMapAt_trivializationAt_self]
  have hd : chartMetric p (z t)
      (Chart.covJ (Chart.christoffel (chartMetric p) (z t)) (inFrame J p)
        (z t) (curveVelocity I₀ γ t) (X t)) (Y t) =
      ⟪nablaJ J (γ t) (curveVelocity I₀ γ t) (W t), Z t⟫ := by
    rw [hx,hy]
    exact scalar_metric_center (γ t) _ _
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  have hopen : IsOpen (extChartAt I₀ p).source := by simpa [mfld_simps] using (chartAt E p).open_source
  filter_upwards [hγ.continuousAt.eventually (hopen.mem_nhds hp)] with s hs
  dsimp only [z,Function.comp_apply]
  rw [chartMetric_apply,frame_intertwines J p ((extChartAt I₀ p).map_source hs)]
  unfold X Y
  rw [sectionCoord_apply,sectionCoord_apply]
  exact (inPairChart_apply (f:=fun x U V => ⟪J x U,V⟫) p hs (W s) (Z s)).symm

end MAKH.GeoPath


