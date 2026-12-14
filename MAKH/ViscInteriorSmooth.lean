module

public import MAKH.ViscInteriorContact
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology MeasureTheory Measure MAKH.Frozen
open scoped Convolution ContDiff

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {u : V → ℝ} {l L : ℝ}

/-- Smooth approximation from a subsolution alone, with the original operator
and the original ellipticity constants. Only interior continuity is required. -/
theorem smooth_approx (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)
    (hG : UnitOperator l L G) (hc : ContinuousOn u (ball 0 1))
    (hu : Perron.IsSubsolution e G u) :
    SmoothApprox e G u := by
  classical
  let : Nontrivial V := ⟨_,_,e.orthonormal.ne_zero (Classical.arbitrary d)⟩
  borelize V
  let μ : Measure V := addHaar
  intro K hK hkc ε hε
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨y,hy,hmax⟩ := hkc.exists_isMaxOn hne continuous_norm.continuousOn
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp (hK hy)
  obtain ⟨r,hr,hr'⟩ := exists_between hy'
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  let B := closedBall (0:V) R
  have hB : B ⊆ ball (0:V) 1 := closedBall_subset_ball hR'
  have hsub : K ⊆ ball (0:V) r := fun x hx =>
    mem_ball_zero_iff.mpr ((show ‖x‖ ≤ ‖y‖ from hmax hx).trans_lt hr)
  have hsub' : ball (0:V) r ⊆ B := ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le)
  let g : C(↥B,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp (hc.mono hB)⟩
  obtain ⟨f,hf⟩ := g.exists_restrict_eq isClosed_closedBall
  have hfu (x : V) (hx : x ∈ B) : f x = u x := DFunLike.congr_fun hf (⟨x,hx⟩ : ↥B)
  obtain ⟨a,ha,had⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:V) R).uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε/2) (half_pos hε)
  let δ := min a (R-r)
  have hδ : 0 < δ := lt_min ha (sub_pos.mpr hR)
  let φ : ContDiffBump (0:V) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let q := φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : V → ℝ)
  have hq : ContDiff ℝ 2 q :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      f.continuous.locallyIntegrable
  have hs (z : V) (hz : φ.normed μ z ≠ 0) : ‖z‖ < δ := by
    have hz' : z ∈ Function.support (φ.normed μ) := hz
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hz'
    exact hz'
  have hloc (p : V) (hp : p ∈ ball (0:V) r) (z : V) (hz : φ.normed μ z ≠ 0) : p-z ∈ B := by
    have hz' := (hs z hz).trans_le (min_le_right a (R-r))
    have hp' := mem_ball_zero_iff.mp hp
    exact mem_closedBall_zero_iff.mpr ((norm_sub_le p z).trans (by linarith only [hz',hp']))
  refine ⟨q,fun x hx => ⟨hq.contDiffAt,?_,?_⟩⟩
  · apply convolution_is_classical_subsolution e hl hL hG hu φ.continuous_normed
      φ.hasCompactSupport_normed φ.nonneg_normed φ.integral_normed f.continuous hq (fun _ => rfl)
    filter_upwards [isOpen_ball.mem_nhds (hsub hx)] with p hp z hz
    exact ⟨hB (hloc p hp z hz),hfu _ (hloc p hp z hz)⟩
  · have hk : Integrable (φ.normed μ) μ :=
      φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
    have hi : Integrable (fun z => φ.normed μ z * f (x-z)) μ :=
      (φ.continuous_normed.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right
          (f' := fun z => f (x-z)))
    have h := norm_integral_le_of_norm_le (f := fun z => φ.normed μ z * f (x-z) - φ.normed μ z * f x)
      (hk.mul_const (ε/2)) (by
        filter_upwards with z
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed z)]
        by_cases hz : φ.normed μ z = 0
        · simp [hz]
        have hz' := (hs z hz).trans_le (min_le_left a (R-r))
        have hdist := had (x-z) (hloc x (hsub hx) z hz) x (hsub' (hsub hx))
          (by simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using hz')
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hdist.le)
          (φ.nonneg_normed z))
    rw [integral_sub hi (hk.mul_const _),integral_mul_const,integral_mul_const,
      φ.integral_normed,one_mul,one_mul,Real.norm_eq_abs,hfu x (hsub' (hsub hx))] at h
    exact h.trans_lt (half_lt_self hε)

end MAKH.ViscInterior
