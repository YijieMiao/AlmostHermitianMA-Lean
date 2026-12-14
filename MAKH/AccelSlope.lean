module
public import MAKH.AccelGauge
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

open MAKH.OrbitCenter
open scoped RealInnerProductSpace

theorem radial_norm (x : M) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z, ‖P t Z‖ = ‖Z‖ := by
  let γ := maximalGeodesic I₀ M x X
  have hγ := geodesic_smooth X
  have hd := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
    (hγ.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp))
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp (hp.2.and hd)
  filter_upwards [ball_mem_nhds (0:ℝ) hρ] with t ht
  intro Z
  let V := fun q => P q Z
  let f := fun q => ⟪V q,V q⟫
  have hf (q : ℝ) (hq : q ∈ ball (0:ℝ) ρ) : HasDerivAt f 0 q := by
    obtain ⟨hw,hg⟩ := hs hq
    obtain ⟨hV,hz⟩ := hw Z
    have hm := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ q)
    have hv := differentiableAt_sectionCoord γ V (hV.mdifferentiableAt (by simp)) hm
    have hh := (isMetricCompatible_leviCivitaConnection (I:=I₀) (M:=M)).hasDerivAt_inner_alongCurve
      (hg.mdifferentiableAt one_ne_zero) hv hv
    change alongCurve (leviCivitaConnection I₀ M) γ V q = 0 at hz
    rw [hz,inner_zero_left,inner_zero_right,add_zero] at hh
    exact hh
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) ρ).isPreconnected
    (fun q hq => (hf q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hf q hq).deriv) ht (mem_ball_self hρ)
  have h0 {y : M} (W : TangentSpace I₀ y) (hy : y = x) (hw : W = Z) : ‖W‖ = ‖Z‖ := by
    subst y;rw [hw]
  simp only [f,V,real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he |>.trans
    (h0 _ (maximalGeodesic_zero _ _) (hp.1 Z))

theorem gauge_norm (x : M) (F : Frame (I:=I₀) x) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ Z, ‖gauge x F X P t Z‖ = ‖Z‖ := by
  filter_upwards [radial_norm x hp] with t ht
  intro Z
  rw [← (F (t • X)).norm_map,gauge_apply,riemannianExp_smul]
  exact ht Z

theorem gauge_slope (x : M) {δ C : ℝ} {F : Frame (I:=I₀) x} (hf : SmoothFrame δ F)
    (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) (hC : 0 ≤ C)
    (hb : ∀ Z : TangentSpace I₀ x, ‖Z‖ = 1 →
      ‖alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X)
        (fun t : ℝ => F (t • X) Z) 0‖ ≤ C) :
    ‖deriv (gauge x F X P) 0‖ ≤ C := by
  let γ := maximalGeodesic I₀ M x X
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro W hW
  let Y := deriv (gauge x F X P) 0 W
  by_cases hy : Y = 0
  · change ‖Y‖ ≤ _
    simpa [hy] using hC
  have hpos := norm_pos_iff.mpr hy
  let Z := ‖Y‖⁻¹ • Y
  have hZ : ‖Z‖ = 1 := by
    unfold Z;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  let V : ∀ t, TangentSpace I₀ (γ t) := fun t => F (t • X) Z
  let U := fun t => P t W
  have hg := (geodesic_smooth X).mdifferentiableAt (by simp)
  have hv := (moving_frame_smooth x hf hδ X Z).mdifferentiableAt (by simp)
  have hu := (hp.2.self_of_nhds W).1.mdifferentiableAt (by simp)
  have hm := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ 0)
  have hd := (isMetricCompatible_leviCivitaConnection (I:=I₀) (M:=M)).hasDerivAt_inner_alongCurve
    hg (differentiableAt_sectionCoord γ V hv hm) (differentiableAt_sectionCoord γ U hu hm)
  have hu0 : alongCurve (leviCivitaConnection I₀ M) γ U 0 = 0 := (hp.2.self_of_nhds W).2
  rw [hu0,inner_zero_right,add_zero] at hd
  have hf' := ((gauge_smooth x hf hδ hp).differentiableAt (by simp)).hasDerivAt
  have hd' := (hasDerivAt_const (0:ℝ) Z).inner ℝ (hf'.clm_apply (hasDerivAt_const (0:ℝ) W))
  have he : (fun t => ⟪Z,gauge x F X P t W⟫) =ᶠ[𝓝 0] fun t => ⟪V t,U t⟫ :=
    Eventually.of_forall (gauge_inner x F X P Z W)
  have hi := hd'.unique (hd.congr_of_eventuallyEq he)
  simp only [map_zero,add_zero,inner_zero_left] at hi
  have he' : ⟪Z,Y⟫ = ‖Y‖ := by
    unfold Z;rw [real_inner_smul_left,real_inner_self_eq_norm_sq];field_simp
  have hn : ‖U 0‖ = 1 := ((radial_norm x hp).self_of_nhds W).trans hW
  change ‖Y‖ ≤ C
  rw [← he',hi]
  exact (real_inner_le_norm _ _).trans (by rw [hn,mul_one];exact hb Z hZ)

end MAKH.Accel
