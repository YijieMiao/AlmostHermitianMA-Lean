module
public import MAKH.AccelActual
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- The differential pulled back by parallel transport changes at most
linearly in the length of the geodesic. The Hessian bound is local. -/
theorem dphi_change (x : M) (V : TangentSpace I₀ x)
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x V t)}
    (hp : Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x V) P)
    (h0 : ∀ W, P 0 W = W)
    {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {K : ℝ} (hk : ∀ y : M, dist x y ≤ ‖V‖ → ∀ U W : TangentSpace I₀ y,
      |hessian I₀ φ y U W| ≤ K*‖U‖*‖W‖)
    (Z : TangentSpace I₀ x) :
    |mvfderiv I₀ φ (maximalGeodesic I₀ M x V 1) (P 1 Z) - mvfderiv I₀ φ x Z| ≤
      K*‖V‖*‖Z‖ := by
  let γ := maximalGeodesic I₀ M x V
  let W := fun t => P t Z
  let Y := fun t => mgradient I₀ φ (γ t)
  let f := fun t => inner ℝ (Y t) (W t)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ K*‖V‖*‖Z‖ := by
    have hi : t ∈ geodesicInterval I₀ M x V :=
      ordConnected_geodesicInterval.out zero_mem_geodesicInterval
        (mem_expDomain_iff.mp (by rw [expDomain_eq_univ_of_completeSpace];exact mem_univ _)) ht
    have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t :=
      ((isGeodesicCurveOnFrom_maximalGeodesic x V).isGeodesicCurveOn.contMDiffAt_infty
        (isOpen_geodesicInterval.mem_nhds hi)).mdifferentiableAt (by simp)
    have hw := mdifferentiable_mgradient hφ
    have hY : MDifferentiableAt 𝓘(ℝ) (I₀).tangent
        (fun s ↦ TotalSpace.mk' E (γ s) (Y s)) t := (hw _).comp t hγ
    obtain ⟨hW,hz⟩ := (hp t ht).2 Z
    have hm := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ t)
    have hd := (isMetricCompatible_leviCivitaConnection (I:=I₀) (M:=M)).hasDerivAt_inner_alongCurve
      hγ (differentiableAt_sectionCoord γ Y hY hm)
        (differentiableAt_sectionCoord γ W (hW.mdifferentiableAt (by simp)) hm)
    have h₁ : alongCurve (leviCivitaConnection I₀ M) γ Y t =
        leviCivitaConnection I₀ M (mgradient I₀ φ) (γ t) (curveVelocity I₀ γ t) :=
      alongCurve_pullback _ γ (mgradient I₀ φ) (hasMFDerivAt_curveVelocity hγ) (hw _)
    change alongCurve (leviCivitaConnection I₀ M) γ W t = 0 at hz
    rw [hz,h₁,inner_zero_right,add_zero,← hessian_def] at hd
    have hdist : dist x (γ t) ≤ ‖V‖ := by
      rw [show γ t = riemannianExp I₀ M x (t • V) from (riemannianExp_smul x V t).symm]
      apply (dist_riemannianExp_le (I:=I₀) x _).trans
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hb := hk _ hdist (curveVelocity I₀ γ t) (W t)
    rw [show ‖curveVelocity I₀ γ t‖ = ‖V‖ from norm_curveVelocity_maximalGeodesic hi,
      show ‖W t‖ = ‖Z‖ from hp.norm ht Z] at hb
    exact ⟨hd.differentiableAt.hasDerivAt,by rw [show deriv f t = _ from hd.deriv, Real.norm_eq_abs];exact hb⟩
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).1.hasDerivWithinAt) (fun t ht => (h t ht).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hstart {y : M} (U : TangentSpace I₀ y) (hy : y = x) (hu : U = Z) :
      mvfderiv I₀ φ y U = mvfderiv I₀ φ x Z := by subst y;rw [hu]
  unfold f Y W at hh
  rw [inner_mgradient,inner_mgradient,
    hstart _ (maximalGeodesic_zero _ _) (h0 Z),sub_zero,norm_one,mul_one,Real.norm_eq_abs] at hh
  exact hh

end MAKH.Accel
