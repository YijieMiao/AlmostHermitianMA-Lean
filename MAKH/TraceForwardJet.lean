module

public import MAKH.TraceConverseNorm
public import MAKH.MaxBaseDriftNorm
public import MAKH.CTWSolveGeometry

@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open FiberBundle

set_option backward.isDefEq.respectTransparency false in
private theorem center_hessian {u : M → ℝ} {p : M} (hu : ContMDiffAt I₀ 𝓘(ℝ) 2 u p)
    (v w : TangentSpace I₀ p) :
    hessian I₀ u p v w = Chart.realHessian (Chart.christoffel (chartMetric p) (chartAt V p p))
      (localPotential V u p) (chartAt V p p) v w := by
  let X := FiberBundle.extend (E := (TangentSpace I₀ : M → Type _)) V v
  let Y := FiberBundle.extend (E := (TangentSpace I₀ : M → Type _)) V w
  have hX : ContMDiffAt I₀ (𝓘(ℝ,V)).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle I₀ M)) p :=
    contMDiffAt_extend _ _ _
  have hY : ContMDiffAt I₀ (𝓘(ℝ,V)).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle I₀ M)) p :=
    contMDiffAt_extend _ _ _
  have he := hessian_apply_eq_mvfderiv_sub p hu X Y (hY.mdifferentiableAt one_ne_zero)
  have hc := leviHessian_chartMetric hu (hX.mdifferentiableAt one_ne_zero) hY
  rw [← show X p = v from extend_apply_self _ _,← show Y p = w from extend_apply_self _ _,he]
  exact hc

/-- In an arbitrary chart, including points away from the centre, the
covariant Hessian pulls back to D²u minus the Christoffel correction. -/
theorem chart_hessian {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M)
    {z : V} (hz : z ∈ (extChartAt I₀ p).target) (X Y : V) :
    Chart.realHessian (Chart.christoffel (chartMetric p) z) (localPotential V φ p) z X Y =
      hessian I₀ φ ((extChartAt I₀ p).symm z) (chartTangent p z X) (chartTangent p z Y) := by
  let q := (extChartAt I₀ p).symm z
  let F := changeChart V p q
  have hq : (extChartAt I₀ p).symm z ∈ (chartAt V q).source := mem_chart_source V q
  have hs : Function.Surjective (fderiv ℝ F z) :=
    LinearMap.surjective_of_injective (f:=(fderiv ℝ F z).toLinearMap)
      (change_injective p q hz hq)
  have ht := change_target p q hq
  have hu : ContDiffAt ℝ 2 (localPotential V φ q) (F z) :=
    (chartAt V q).open_target.contDiffOn_iff.mp (potential_smoothOn hφ q subset_rfl)
      (mem_chart_target V q)
  have he : localPotential V φ p =ᶠ[𝓝 z] localPotential V φ q ∘ F :=
    (change_inverse p q hz hq).symm.fun_comp φ
  have H := Chart.realHessian_transition (chartMetric_isChartMetric p) (chartMetric_isChartMetric q)
    hz ht ((change_smooth p q hz hq).of_le (by simp)) hs
    (by
      filter_upwards [change_near p q hz hq] with t h
      exact change_form p q h.1 h.2 (fun x => innerSL ℝ (E:=TangentSpace I₀ x))) hu X Y
  rw [center_hessian (hφ _)]
  have hA (u) : fderiv ℝ F z u = (chartTangent p z u : V) := change_center_fderiv p z hz u
  rw [hA,hA] at H
  refine Eq.trans ?_ H
  unfold Chart.realHessian
  rw [he.fderiv_eq, (he.fderiv (𝕜:=ℝ)).fderiv_eq]

end MAKH.TraceForward
