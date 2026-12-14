module

public import MAKH.ViscInteriorLipschitz

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology MeasureTheory Measure MAKH.Frozen
open scoped Convolution ContDiff NNReal

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {u : V → ℝ} {l L M ε : ℝ}

/-- Preserve the Lipschitz constant while approximating on a slightly smaller ball. -/
theorem gradient_approx (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hs : Perron.IsSubsolution e G u) (hM : 0 < M)
    (hu : ∀ x ∈ ball (0:V) (1/2), ∀ y ∈ ball (0:V) (1/2), |u x-u y| ≤ M*‖x-y‖)
    (hε : 0 < ε) :
    ∃ w : V → ℝ, ContDiff ℝ 2 w ∧
      (∀ x ∈ closedBall (0:V) (3/8), 0 ≤ G (hessian e w x) ∧ |w x-u x| ≤ ε) ∧
      (∀ x y, |w x - w y| ≤ M * ‖x-y‖) ∧ (∀ x, ‖fderiv ℝ w x‖ ≤ M) := by
  classical
  let : Nontrivial V := ⟨_,_,e.orthonormal.ne_zero (Classical.arbitrary d)⟩
  borelize V
  let μ : Measure V := addHaar
  let C : ℝ≥0 := ⟨M,hM.le⟩
  have hlip : LipschitzOnWith C u (ball 0 (1/2)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    exact hu x hx y hy
  obtain ⟨f,hf,he⟩ := hlip.extend_real
  let δ := min (1/16) (ε/M)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hM)
  let φ : ContDiffBump (0:V) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let w := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hw : ContDiff ℝ 2 w :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.continuous.locallyIntegrable
  have hz (z) (hne : φ.normed μ z ≠ 0) : ‖z‖ < δ := by
    have hb : z ∈ Function.support (φ.normed μ) := hne
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hb
    exact hb
  have hk : Integrable (φ.normed μ) μ :=
    φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  let H (x z : V) := φ.normed μ z * f (x-z)
  have hi (x : V) : Integrable (H x) μ :=
    (φ.continuous_normed.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right (f' := fun z => f (x-z)))
  have hfd (x y) : |f x - f y| ≤ M * ‖x-y‖ := by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using! hf.dist_le_mul x y
  have hwd (x y) : |w x-w y| ≤ M * ‖x-y‖ := by
    have h := norm_integral_le_of_norm_le (f := fun z => H x z - H y z)
      (hk.mul_const (M*‖x-y‖)) (by
        filter_upwards with z
        unfold H
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed z)]
        have hd := hfd (x-z) (y-z)
        rw [sub_sub_sub_cancel_right] at hd
        exact mul_le_mul_of_nonneg_left hd (φ.nonneg_normed z))
    rw [integral_sub (hi x) (hi y),integral_mul_const,φ.integral_normed,one_mul,Real.norm_eq_abs] at h
    exact h
  have hlw : LipschitzWith C w := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact hwd x y
  refine ⟨w,hw,?_,hwd,fun _ => norm_fderiv_le_of_lipschitz ℝ hlw⟩
  intro x hx
  have hx' := mem_closedBall_zero_iff.mp hx
  constructor
  · apply convolution_is_classical_subsolution e hl hL hG hs φ.continuous_normed
      φ.hasCompactSupport_normed φ.nonneg_normed φ.integral_normed hf.continuous hw (fun _ => rfl)
    have ht : ‖x‖ < 7/16 := by linarith
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht)] with p hp z hne
    have h : p-z ∈ ball (0:V) (1/2) :=
      mem_ball_zero_iff.mpr ((norm_sub_le p z).trans_lt (by
        linarith only [mem_ball_zero_iff.mp hp,(hz z hne).trans_le (min_le_left _ _)]))
    exact ⟨ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) h,(he h).symm⟩
  · have h := norm_integral_le_of_norm_le (f := fun z => H x z - φ.normed μ z * f x)
      (hk.mul_const ε) (by
        filter_upwards with z
        unfold H
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed z)]
        by_cases hne : φ.normed μ z = 0
        · simp [hne]
        have hd := hfd (x-z) x
        rw [sub_sub_cancel_left,norm_neg,mul_comm] at hd
        exact mul_le_mul_of_nonneg_left
          (hd.trans ((le_div_iff₀ hM).mp ((hz z hne).trans_le (min_le_right _ _)).le))
          (φ.nonneg_normed z))
    rw [integral_sub (hi x) (hk.mul_const _),integral_mul_const,integral_mul_const,
      φ.integral_normed,one_mul,one_mul,Real.norm_eq_abs] at h
    rw [he (mem_ball_zero_iff.mpr (show ‖x‖ < 1/2 by linarith))]
    exact h

end MAKH.ViscInterior
