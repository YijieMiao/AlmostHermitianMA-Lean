module
public import Paper.MeanSmooth

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

open ContinuousLinearMap
open scoped Convolution
namespace Kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Kernel μ)
    {z : E} {e : ℝ}

open scoped Topology

variable [CompleteSpace F] {g : E → F}

/-- The pointwise bound by any modulus of continuity, valid for all
three choices of the tensor field, including the full real Hessian. -/
theorem error_le (hg : Continuous g) (he : 0 ≤ e) {B : ℝ}
    (hb : ∀ h : E, ‖h‖ ≤ e → ‖g (z+h) - g z‖ ≤ B) :
    ‖k.mollify g e z - g z‖ ≤ B := by
  have hi : Integrable (fun x : E => k.q ‖x‖) μ := by
    apply k.smooth.continuous.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (isCompact_closedBall (0:E) 1) fun x hx =>
      k.cut _ (le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))
  have hc : (∫ x, k.q ‖x‖ • g z ∂μ) = g z := by
    rw [integral_smul_const,k.mass,one_smul]
  have hh : k.mollify g e z - g z =
      ∫ x, k.q ‖x‖ • g (z-e • x) - k.q ‖x‖ • g z ∂μ := by
    rw [integral_sub (k.integrable hg _ _) (hi.smul_const _),hc]
    rfl
  rw [hh]
  refine (norm_integral_le_of_norm_le (hi.mul_const B) ?_).trans_eq ?_
  · filter_upwards with x
    simp only [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (k.nonneg _)]
    by_cases hx : ‖x‖ ≤ 1
    · apply mul_le_mul_of_nonneg_left _ (k.nonneg _)
      rw [sub_eq_add_neg z]
      apply hb
      rw [norm_neg,norm_smul,Real.norm_of_nonneg he]
      exact mul_le_of_le_one_right he hx
    simp [k.cut _ (le_of_not_ge hx)]
  · rw [integral_mul_const,k.mass,one_mul]

theorem uniform (hg : Continuous g) (hc : HasCompactSupport g) :
    TendstoUniformly (k.mollify g) g (𝓝[>] 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hg)
    (ε/2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with e he
  intro z
  rw [dist_comm,dist_eq_norm]
  refine (k.error_le hg he.1.le (B:=ε/2) ?_).trans_lt (half_lt_self hε)
  intro h h₁
  rw [← dist_eq_norm]
  exact (hh (by simpa [dist_eq_norm] using h₁.trans_lt he.2)).le


local instance jetNormLimit : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

local instance jetSpaceLimit : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E:=E) (F:=E →L[ℝ] ℝ) (σ₁₂:=RingHom.id ℝ)

theorem uniform_c2 (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    TendstoUniformly (k.mollify f) f (𝓝[>] 0) ∧
    TendstoUniformly (fun e => fderiv ℝ (k.mollify f e)) (fderiv ℝ f) (𝓝[>] 0) ∧
    TendstoUniformly (fun e => Jet.d2 (k.mollify f e)) (Jet.d2 f) (𝓝[>] 0) := by
  refine ⟨k.uniform hf.continuous hc,?_,?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (k.uniform (hf.continuous_fderiv (by decide)) (hc.fderiv ℝ)) ε hε,
      self_mem_nhdsWithin] with e he he'
    simpa only [k.derivative (hf.of_le (by decide)) hc (show 0 < e from he')] using he
  · have h₂ : Continuous (Jet.d2 f) :=
      (hf.fderiv_right (m:=1) le_rfl).continuous_fderiv one_ne_zero
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (k.uniform (g:=Jet.d2 f) h₂ ((hc.fderiv ℝ).fderiv ℝ)) ε hε,
      self_mem_nhdsWithin] with e he he'
    simpa only [k.hessian hf hc (show 0 < e from he')] using he

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem eq_near {p : E} {g' : E → F} (he : 0 ≤ e) (hz : dist z p + e < R)
    (h : EqOn g g' (closedBall p R)) :
    k.mollify g e =ᶠ[𝓝 z] k.mollify g' e := by
  have hh : ∀ᶠ y in 𝓝 z, dist y p + e < R :=
    ((continuous_id.dist continuous_const).add continuous_const).continuousAt.eventually
      (gt_mem_nhds hz)
  filter_upwards [hh] with y hy
  rw [k.integral_ball,k.integral_ball]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hm : dist (y - e • x) y ≤ e :=
    mem_closedBall.mp (shift_mem ⟨he,le_rfl⟩ (ball_subset_closedBall hx))
  rw [h (show y - e • x ∈ closedBall p R from
    mem_closedBall.mpr ((dist_triangle _ y _).trans (by linarith)))]

end Kernel
end MAKH.BT.Radial
