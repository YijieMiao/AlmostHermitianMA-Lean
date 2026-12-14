module

public import MAKH.FrozenChainPDE
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

/-!
# Smooth normalized averages preserving ellipticity

The same nonnegative translation kernel is used at every point.
It preserves all bounds on increments in fixed directions, and all
concavity inequalities, before the subtraction at zero.
-/

noncomputable section

open Function MeasureTheory Measure ContinuousLinearMap Metric Set Matrix
open scoped Convolution ContDiff Matrix.Norms.L2Operator MatrixOrder

namespace MAKH.Frozen

section Kernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform approximation, retaining every global lower bound on
translation differences. Reversing x and y gives upper bounds. -/
theorem smooth_concave_average {f : E → ℝ} (hu : UniformContinuous f)
    (hc : ConcaveOn ℝ univ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConcaveOn ℝ univ g ∧
      (∀ x, |g x - f x| ≤ ε) ∧
      ∀ x y : E, ∀ a : ℝ, (∀ z, a ≤ f (x-z) - f (y-z)) → a ≤ g x - g y := by
  borelize E
  let μ : Measure E := addHaar
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  let φ : ContDiffBump (0:E) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  let H := fun x z ↦ φ.normed μ z * f (x-z)
  have hk : Integrable (φ.normed μ) μ :=
    φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hi (x : E) : Integrable (H x) μ := by
    have hx : Continuous (fun z => f (x-z)) := hu.continuous.comp (continuous_const.sub continuous_id)
    exact (φ.continuous_normed.mul hx).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right (f' := fun z ↦ f (x-z)))
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    hu.continuous.locallyIntegrable,⟨convex_univ,?_⟩,?_,?_⟩
  · intro x _ y _ a b ha hb hab
    have h := integral_mono (((hi x).const_mul a).add ((hi y).const_mul b))
      (hi (a • x + b • y)) (fun z ↦ by
        have hz := hc.2 (mem_univ (x-z)) (mem_univ (y-z)) ha hb hab
        rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul] at hz
        simp only [smul_eq_mul] at hz
        simp only [Pi.add_apply,H]
        rw [mul_left_comm a,mul_left_comm b,← mul_add]
        exact mul_le_mul_of_nonneg_left hz (φ.nonneg_normed z))
    simp only [Pi.add_apply] at h
    rw [integral_add ((hi x).const_mul a) ((hi y).const_mul b),
      integral_const_mul,integral_const_mul] at h
    exact h
  · intro x
    have h := norm_integral_le_of_norm_le (f := fun z ↦ H x z - φ.normed μ z * f x)
      (hk.mul_const ε) (by
        filter_upwards with z
        unfold H
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed z)]
        by_cases hz : φ.normed μ z = 0
        · simp [hz]
        have hz' : z ∈ Function.support (φ.normed μ) := hz
        rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hz'
        have hx := hd (a := x-z) (b := x) (by simpa only [dist_eq_norm,sub_sub_cancel_left,
          norm_neg] using hz')
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hx.le)
          (φ.nonneg_normed z))
    rw [integral_sub (hi x) (hk.mul_const _),integral_mul_const,integral_mul_const,
      φ.integral_normed,one_mul,one_mul,Real.norm_eq_abs] at h
    exact h
  · intro x y a h
    have hb := integral_mono (hk.mul_const a) ((hi x).sub (hi y)) (fun z ↦ by
      simp only [Pi.sub_apply,H,←mul_sub]
      exact mul_le_mul_of_nonneg_left (h z) (φ.nonneg_normed z))
    simp only [Pi.sub_apply] at hb
    rw [integral_sub (hi x) (hi y),integral_mul_const,φ.integral_normed,one_mul] at hb
    exact hb

end Kernel

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For an operator uniformly continuous on the whole matrix space, the
normalized approximation is uniformly close on the entire space. -/
theorem smooth_unit_uniform {l L : ℝ} {G : Matrix d d ℝ → ℝ}
    (hG : UnitOperator l L G) (hu : UniformContinuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ ContDiff ℝ ∞ H ∧
      ∀ Q : Matrix d d ℝ, |H Q - G Q| ≤ ε := by
  obtain ⟨g,hg,hc,he,hi⟩ := smooth_concave_average hu hG.2.2.1 (half_pos hε)
  let H := fun X ↦ g X - g 0
  have hs : ContDiff ℝ ∞ H := hg.sub contDiff_const
  refine ⟨H,⟨sub_self _,hs.continuous,⟨convex_univ,?_⟩,?_⟩,hs,?_⟩
  · intro x hx y hy a b ha hb hab
    have h := hc.2 hx hy ha hb hab
    unfold H
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul]
    exact sub_le_sub h le_rfl
  · intro Q N hN
    have hlo := hi (Q+N) Q (l*N.trace) (fun z ↦ by
      rw [add_sub_right_comm]
      exact (hG.2.2.2 _ N hN).1)
    have hhi := hi Q (Q+N) (-(L*N.trace)) (fun z ↦ by
      rw [add_sub_right_comm]
      linarith only [(hG.2.2.2 (Q-z) N hN).2])
    unfold H
    rw [sub_sub_sub_cancel_right]
    exact ⟨hlo,by linarith only [hhi]⟩
  · intro Q
    have h0 := he 0
    rw [hG.1,sub_zero] at h0
    unfold H
    rw [sub_right_comm]
    exact (abs_sub _ _).trans ((add_le_add (he Q) h0).trans_eq (add_halves ε))

end MAKH.Frozen
