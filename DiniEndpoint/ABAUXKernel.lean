module
public import MAKH.MollifyKernel
@[expose] public section
noncomputable section
open Function MeasureTheory Measure ContinuousLinearMap Metric Filter Topology
open scoped Convolution ContDiff
namespace MAKH.AB.Auxiliary
variable {E : Type*} [NormedAddCommGroup E]

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem kernel_constant {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (L : V →L[ℝ] ℝ →L[ℝ] W) {k : E → V} (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : ∀ z, 1 < ‖z‖ → k z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E → ℝ) (x : E) (m : ℝ),
      (∀ z, ‖z‖ ≤ 1 → |g (x-z)| ≤ m) → ‖(k ⋆[L,μ] g) x‖ ≤ C*m := by
  refine ⟨∫ z, ‖L‖ * ‖k z‖ ∂μ,integral_nonneg fun _ => by positivity,?_⟩
  intro g x m hg
  have hi := ((hk.integrable_of_hasCompactSupport hc (μ := μ)).norm.const_mul ‖L‖).mul_const m
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with z
  rcases le_or_gt ‖z‖ 1 with hz|hz
  · exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [Real.norm_eq_abs]; exact hg z hz) (by positivity))
  · simp [hs z hz]

/-- The three estimates use a single normalized kernel.
At a fixed point the subtracted value can be chosen independently
of the values at other points. -/
theorem unit_average (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E → ℝ, Continuous f →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ (x : E) (a m : ℝ), 0 ≤ m →
        (∀ z, ‖z‖ ≤ 1 → |f (x-z)-a| ≤ m) →
        |g x-a| ≤ C*m ∧ ‖fderiv ℝ g x‖ ≤ C*m ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C*m := by
  borelize E
  let μ : Measure E := addHaar
  let φ : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  let k := φ.normed μ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hcs : HasCompactSupport k := φ.hasCompactSupport_normed
  have hc : ContDiff ℝ ∞ k := φ.contDiff_normed
  have hc' := hc.fderiv_right (m := ∞) (by simp)
  have hc'' := hc'.fderiv_right (m := ∞) (by simp)
  have hs (z : E) (hz : 1 < ‖z‖) : k =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    by_contra hn
    have he : w ∈ support (φ.normed μ) := hn
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at he
    exact not_lt.mpr (le_of_lt hw) he
  obtain ⟨C₀,h₀,hk₀⟩ := kernel_constant (μ := μ) L hc.continuous hcs
    (fun z hz => (hs z hz).eq_of_nhds)
  obtain ⟨C₁,h₁,hk₁⟩ := kernel_constant (μ := μ) (L.precompL E) hc'.continuous
    (hcs.fderiv ℝ) (fun z hz => by rw [(hs z hz).fderiv_eq]; simp)
  obtain ⟨C₂,h₂,hk₂⟩ := kernel_constant (μ := μ) (W := E →L[ℝ] E →L[ℝ] ℝ) ((L.precompL E).precompL E) hc''.continuous
    ((hcs.fderiv ℝ).fderiv ℝ) (fun z hz => by rw [(hs z hz).fderiv.fderiv_eq]; simp)
  refine ⟨1+C₀+C₁+C₂,by linarith,?_⟩
  intro f hf
  let g := k ⋆[L,μ] f
  refine ⟨g,hcs.contDiff_convolution_left _ hc hf.locallyIntegrable,?_⟩
  intro x a m hm h
  let q := fun y => f y-a
  have hq : Continuous q := hf.sub continuous_const
  have hsub : (fun y => g y-a) = k ⋆[L,μ] q := by
    funext y
    change (∫ z, k z * f (y-z) ∂μ) - a = ∫ z, k z * (f (y-z)-a) ∂μ
    have hi : Integrable (fun z => k z * f (y-z)) μ :=
      (hc.continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hcs.mul_right (f' := fun z => f (y-z)))
    have hi' : Integrable k μ := hc.continuous.integrable_of_hasCompactSupport hcs
    simp_rw [mul_sub]
    rw [integral_sub hi (hi'.mul_const a),integral_mul_const,show ∫ z, k z ∂μ = 1 from
      φ.integral_normed,one_mul]
  have hd : fderiv ℝ g = fderiv ℝ k ⋆[L.precompL E,μ] q := by
    funext y
    rw [← fderiv_sub_const a,hsub]
    exact (hcs.hasFDerivAt_convolution_left _ (hc.of_le (by simp)) hq.locallyIntegrable y).fderiv
  have hd' := ((hcs.fderiv ℝ).hasFDerivAt_convolution_left (L.precompL E)
    (hc'.of_le (by simp)) (hq.locallyIntegrable (μ := μ)) x).fderiv
  rw [← Real.norm_eq_abs,show g x-a = (k ⋆[L,μ] q) x from congrFun hsub x,hd,hd']
  exact ⟨(hk₀ q x m h).trans (mul_le_mul_of_nonneg_right (by linarith) hm),
    (hk₁ q x m h).trans (mul_le_mul_of_nonneg_right (by linarith) hm),
    (hk₂ q x m h).trans (mul_le_mul_of_nonneg_right (by linarith) hm)⟩

private theorem ball_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) (v : V) :
    ‖a • v‖ = |a| * ‖v‖ := by rw [norm_smul,Real.norm_eq_abs]

/-- Pullback by dilation keeps the constant independent of the scale. -/
theorem scaled_average (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E → ℝ, Continuous f → ∀ δ : ℝ, 0 < δ →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ (x : E) (a m : ℝ), 0 ≤ m →
        (∀ z, ‖z‖ ≤ δ → |f (x-z)-a| ≤ m) →
        |g x-a| ≤ C*m ∧ δ*‖fderiv ℝ g x‖ ≤ C*m ∧
          δ^2*‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C*m := by
  obtain ⟨C,hC,h⟩ := unit_average E
  refine ⟨C,hC,?_⟩
  intro f hf δ hδ
  obtain ⟨g,hg,he⟩ := h (fun y => f (δ • y)) (hf.comp (continuous_const.smul continuous_id))
  refine ⟨fun y => g (δ⁻¹ • y),hg.comp (contDiff_const.smul contDiff_id),?_⟩
  intro x a m hm hq
  have hp := he (δ⁻¹ • x) a m hm (fun z hz => by
    rw [smul_sub,smul_inv_smul₀ hδ.ne']
    apply hq
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hz)
  have hd : fderiv ℝ (fun y => g (δ⁻¹ • y)) =
      δ⁻¹ • (fun y => fderiv ℝ g (δ⁻¹ • y)) := by
    funext y
    rw [Pi.smul_apply,fderiv_comp_smul]
  refine ⟨hp.1,?_,?_⟩
  · rw [hd,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),
      mul_inv_cancel_left₀ hδ.ne']
    exact hp.2.1
  · rw [hd,fderiv_const_smul_field (𝕜:=ℝ) (f:=fun y => fderiv ℝ g (δ⁻¹ • y)) δ⁻¹,
      Pi.smul_apply,fderiv_comp_smul,smul_smul]
    rw [ball_scale (V := E →L[ℝ] E →L[ℝ] ℝ) (δ⁻¹ * δ⁻¹) (fderiv ℝ (fderiv ℝ g) (δ⁻¹ • x)),
      abs_of_pos (by positivity : 0 < δ⁻¹*δ⁻¹),← mul_assoc,
      show δ^2*(δ⁻¹*δ⁻¹) = 1 by field_simp,one_mul]
    exact hp.2.2

end MAKH.AB.Auxiliary
