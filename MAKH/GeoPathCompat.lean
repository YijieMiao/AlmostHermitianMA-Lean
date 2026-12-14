module

public import MAKH.Almost
public import MAKH.GeoPathParallelCoord
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold MAKH.AH MAKH.Riemannian
open scoped Manifold ContDiff

namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)

theorem mvf_bound {φ : M → ℝ} {x : M} {G : ℝ}
    (h : ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) : ‖mvfderiv I₀ φ x‖ ≤ G := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (mfderiv I₀ 𝓘(ℝ) φ x)).trans h)
  intro v
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hh := ((mfderiv I₀ 𝓘(ℝ) φ x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [norm_tangentSpace_vectorSpace] at hh
  exact hh

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The compatibility equation for the metric in the chart used by the
volume equation follows from its intrinsic version. -/
theorem center_metric (j : EndField E M) (ωg : TwoField E M)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (x : M) (X : TangentSpace I₀ x) :
    atCenter ωg x X (inFrame j x (chartAt E x x) X) = ‖X‖^2 := by
  let p := extChartAt I₀ x x
  let z := (extChartAt I₀ x).symm p
  change ωg z (chartTangent x p X) (chartTangent x p (inFrame j x p X)) = _
  erw [frame_intertwines j x (mem_extChartAt_target x),hm]
  have he := chart_recovers x (mem_extChartAt_source (I:=I₀) x) X
  rw [continuousLinearMapAt_trivializationAt_self] at he
  have aux (q : M) (v : TangentSpace I₀ q) (hq : q = x) (hv : v = X) :
      inner ℝ v v = ‖X‖^2 := by
    subst q
    subst v
    exact real_inner_self_eq_norm_sq _
  exact aux _ _ (extChartAt_to_inv x) he

end MAKH.GeoPath
