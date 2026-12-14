module

public import MAKH.TraceForwardMetric
public import MAKH.Jet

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

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]

/-- Quantitative two-sided conversion between the derivatives needed in
the frozen equation and the actual Riemannian Hessian. In the upper
bound the supremum is that of this individual smooth function. -/
theorem compare_jets (p : M) {K : Set V} (hK : IsCompact K)
    (hsub : K ⊆ (extChartAt I₀ p).target) {G : ℝ} (hG : 0 ≤ G) :
    ∃ L B D : ℝ, 0 ≤ L ∧ 0 < B ∧ 0 < D ∧
    ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) →
    let u := localPotential V φ p
    ∀ z ∈ K, ‖fderiv ℝ u z‖ ≤ L ∧ ‖Jet.d2 u z‖ ≤ B * (1+hessianSup (E:=V) φ) ∧
      ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
        |hessian I₀ φ ((extChartAt I₀ p).symm z) X X| ≤ D * (‖Jet.d2 u z‖ + 1) := by
  obtain ⟨C,hC,hc⟩ := chart_bounds p hK hsub
  let L := G*C
  have hL : 0 ≤ L := mul_nonneg hG hC.le
  refine ⟨L,C*C+L*C,C*C*(1+L*C),hL,by positivity,by positivity,?_⟩
  intro φ hφ hg u z hz
  let q := (extChartAt I₀ p).symm z
  let H := hessianSup (E:=V) φ
  have : Nonempty M := ⟨q⟩
  have hH : 0 ≤ H := hessianSup_nonneg hφ
  let Γ := Chart.christoffel (chartMetric p) z
  obtain ⟨hΓ,hv,hw⟩ := hc z hz
  have hφ₂ : ContMDiff I₀ 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  have h₁ : ‖fderiv ℝ u z‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hL
    intro X hX
    unfold u
    rw [chart_deriv hφ₂ p (hsub hz)]
    exact ((mvfderiv I₀ φ q).le_opNorm _).trans
      (mul_le_mul (mvf_bound (hg q)) (hv X hX) (norm_nonneg _) hG)
  have hterm (X Y : V) : |fderiv ℝ u z (Γ X Y)| ≤ L * (C * ‖X‖ * ‖Y‖) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ u z).le_opNorm _).trans (mul_le_mul h₁ ?_ (norm_nonneg _) hL)
    exact ((Γ X).le_opNorm Y).trans (mul_le_mul_of_nonneg_right
      ((Γ.le_opNorm X).trans (mul_le_mul_of_nonneg_right hΓ (norm_nonneg _))) (norm_nonneg _))
  refine ⟨h₁,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro X hX
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro Y hY
    have hh : |Chart.realHessian Γ u z X Y| ≤ H * C * C := by
      rw [chart_hessian hφ₂ p (hsub hz)]
      refine ((hessianSup_le_iff hφ hH).mp le_rfl _ _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hv X hX) hH)
        (hv Y hY) (norm_nonneg _) (by positivity)
    have ht := hterm X Y
    rw [hX,hY,mul_one,mul_one] at ht
    rw [Real.norm_eq_abs]
    change |fderiv ℝ (fderiv ℝ u) z X Y| ≤ _
    have hb := abs_sub_le (fderiv ℝ (fderiv ℝ u) z X Y) (fderiv ℝ u z (Γ X Y)) 0
    rw [sub_zero,sub_zero] at hb
    refine hb.trans ((add_le_add hh ht).trans ?_)
    change H*C*C + L*C ≤ (C*C + L*C)*(1+H)
    nlinarith only [mul_nonneg hL (mul_nonneg hC.le hH),sq_nonneg C]
  intro X hX
  obtain ⟨Y,rfl⟩ := (chartTangent_invertible p (hsub hz)).surjective X
  rw [← chart_hessian hφ₂ p (hsub hz)]
  have hY := hw Y hX
  have hb : |Jet.d2 u z Y Y| ≤ ‖Jet.d2 u z‖ * C * C := by
    rw [← Real.norm_eq_abs]
    exact (((Jet.d2 u z) Y).le_opNorm _).trans
      (mul_le_mul (((Jet.d2 u z).le_opNorm Y).trans
        (mul_le_mul_of_nonneg_left hY (norm_nonneg _))) hY (norm_nonneg _) (by positivity))
  have ht := (hterm Y Y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hY hC.le) hY (norm_nonneg _) (by positivity)) hL)
  refine (abs_sub _ _).trans ((add_le_add hb ht).trans ?_)
  nlinarith only [show 0 ≤ C*C*L*C*‖Jet.d2 u z‖ by positivity,sq_nonneg C]

end MAKH.TraceForward
