module

public import MAKH.FrozenChainPDE
public import MAKH.JetTaylor

@[expose] public section

/-!
# Eliminating the individual Hessian bound in the classical interior estimate

Use the weighted maximum only on the compact ball of radius 3/4. The
solution is assumed C² in the open unit ball, without any smoothness at
the boundary or a quantitative bound on the original Hessian.
-/

noncomputable section

open Set Metric Filter Topology

namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : V → ℝ} {x : V} {s M : ℝ}

/-- A Taylor polynomial on a smaller ball compared with zero controls
the true Hessian by amplitude and Hessian oscillation alone. -/
theorem interior_interpolation (hs : 0 < s) (hM : 0 ≤ M)
    (hu : ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball x s, |u z| ≤ 1)
    (ho : ∀ z ∈ ball x s, ‖Jet.d2 u z - Jet.d2 u x‖ ≤ M) :
    ‖Jet.d2 u x‖ ≤ 128 * (1/s^2 + M) := by
  have h (z : V) (hz : z ∈ ball x (s/2)) :
      |Jet.poly x (u x) (fderiv ℝ u x) (Jet.d2 u x) z - Jet.poly x 0 0 0 z| ≤
        (1/s^2 + M)*s^2 := by
    have hz' : z ∈ ball x s := ball_subset_ball (half_lt_self hs).le hz
    have he := Jet.taylor_error hs hM hu ho z hz'
    rw [show Jet.poly x 0 0 0 z = 0 by simp [Jet.poly],sub_zero,
      add_mul,div_mul_cancel₀ _ (by positivity : s^2 ≠ 0)]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp he, abs_le.mp (hv z hz')])
  have hdiag (v) (hv : ‖v‖ ≤ 1) : |Jet.d2 u x v v| ≤ 64*(1/s^2 + M) := by
    simpa using Jet.central_bound hs h v hv
  have hs' : ∀ v w, Jet.d2 u x v w = Jet.d2 u x w v :=
    (hu x (mem_ball_self hs)).isSymmSndFDerivAt (by simp)
  exact (Jet.bilinear_bound (by positivity) hs' hdiag).trans (le_of_eq (by ring))

/-- Distance weight on the ball of radius 3/4. -/
def innerDepth (x : V) := 3/4 - ‖x‖

omit [NormedSpace ℝ V] in
theorem innerDepth_nonneg (hx : x ∈ closedBall (0:V) (3/4)) : 0 ≤ innerDepth x :=
  sub_nonneg.mpr (mem_closedBall_zero_iff.mp hx)

theorem weighted_peak [FiniteDimensional ℝ V]
    (hu : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 u z) :
    ∃ x ∈ closedBall (0:V) (3/4),
      ∀ z ∈ closedBall (0:V) (3/4),
        innerDepth z ^ 2 * ‖Jet.d2 u z‖ ≤ innerDepth x ^ 2 * ‖Jet.d2 u x‖ := by
  let _ := FiniteDimensional.proper ℝ V
  have hd : Continuous (innerDepth (V:=V)) := continuous_const.sub continuous_norm
  have hc : ContinuousOn (Jet.d2 u) (closedBall (0:V) (3/4)) := by
    intro z hz
    have hz' : z ∈ ball (0:V) 1 := closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1) hz
    exact (((hu z hz').fderiv_right (m:=1) le_rfl).fderiv_right (m:=0)
      (by simp)).continuousAt.continuousWithinAt
  have hcn : ContinuousOn (fun z => ‖Jet.d2 u z‖) (closedBall (0:V) (3/4)) := by
    intro z hz
    exact ContinuousWithinAt.norm (E:=V →L[ℝ] V →L[ℝ] ℝ) (f:=Jet.d2 u) (hc z hz)
  exact (isCompact_closedBall (0:V) (3/4)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ ((hd.pow 2).continuousOn.mul hcn)


private theorem small_interpolation_scale {D ν : ℝ} (hν : 0 < ν) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 512 * D * t^ν ≤ 1/2 := by
  have hc : ContinuousAt (fun t : ℝ => 512 * D * t^ν) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 ν (.inr hν.le))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 512 * D * t^ν < 1/2 :=
    (hc.continuousWithinAt (s := Ioi 0)).eventually
      (gt_mem_nhds (by dsimp;rw [Real.zero_rpow hν.ne',mul_zero];norm_num))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht₀,ht₁,ht'⟩ := (hpos.and (hlt.and ht)).exists
  exact ⟨t,ht₀,ht₁,ht'.le⟩

private theorem weighted_local_ball (hx : x ∈ closedBall (0:V) (3/4))
    (hpeak : ∀ z ∈ closedBall (0:V) (3/4),
        innerDepth z ^ 2 * ‖Jet.d2 u z‖ ≤ innerDepth x ^ 2 * ‖Jet.d2 u x‖) :
    closedBall x (2*(innerDepth x / 2)) ⊆ ball (0:V) 1 ∧
    ∀ y ∈ closedBall x (innerDepth x / 2), ‖Jet.d2 u y‖ ≤ 4*‖Jet.d2 u x‖ := by
  have hd := innerDepth_nonneg hx
  have hs (y : V) : ‖y‖ ≤ dist y x + ‖x‖ := by
    simpa only [dist_zero_right] using dist_triangle y x (0:V)
  constructor
  · intro y hy
    rw [mem_ball_zero_iff]
    simp only [mem_closedBall,innerDepth] at hy
    linarith [hs y]
  intro y hy
  have hb : innerDepth x / 2 ≤ innerDepth y := by
    simp only [mem_closedBall,innerDepth] at hy ⊢
    linarith [hs y]
  rcases hd.eq_or_lt with h0|hp
  · rw [← h0,zero_div,closedBall_zero] at hy
    rw [mem_singleton_iff.mp hy]
    linarith [norm_nonneg (Jet.d2 u x)]
  have hy' : y ∈ closedBall (0:V) (3/4) := by
    rw [mem_closedBall_zero_iff]
    unfold innerDepth at hb hp
    linarith
  have h := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (half_pos hp).le hb 2) (norm_nonneg (Jet.d2 u y))).trans (hpeak y hy')
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
  linarith only [h]


/-- Uniform bound on the half ball. The size of the individual peak is
finite by compactness, then removed from the bound by a fixed choice of t. -/
theorem weighted_interpolation [FiniteDimensional ℝ V]
    {D ν t : ℝ} (hD : 0 < D) (hν : 0 < ν)
    (ht : 0 < t) (ht' : t < 1) (hsmall : 512 * D * t^ν ≤ 1/2)
    (hv : ∀ y ∈ closedBall (0:V) 1, |u y| ≤ 1)
    (hu : ∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x)
    (hlocal : ∀ (x : V) (R M : ℝ), 0 < R → 0 ≤ M →
      closedBall x (2*R) ⊆ ball 0 1 → (∀ y ∈ closedBall x R, ‖Jet.d2 u y‖ ≤ M) →
      ∀ y ∈ closedBall x R, ‖Jet.d2 u y - Jet.d2 u x‖ ≤ D*M*(‖y-x‖/R)^ν) :
    ∀ z ∈ closedBall (0:V) (1/2), ‖Jet.d2 u z‖ ≤ 16384/t^2 := by
  obtain ⟨x,hx,hpeak⟩ := weighted_peak hu
  obtain ⟨hin,hM⟩ := weighted_local_ball hx hpeak
  have hbound : innerDepth x^2 * ‖Jet.d2 u x‖ ≤ 1024/t^2 := by
    rcases (innerDepth_nonneg hx).eq_or_lt with h0|hd
    · rw [← h0,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
    let R := innerDepth x / 2
    have hR : 0 < R := half_pos hd
    have ho := hlocal x R (4*‖Jet.d2 u x‖) hR (by positivity) hin hM
    have hsub : ball x (t*R) ⊆ closedBall x R :=
      (ball_subset_ball (mul_le_of_le_one_left hR.le ht'.le)).trans ball_subset_closedBall
    have hsub' : ball x (t*R) ⊆ ball (0:V) 1 :=
      hsub.trans ((closedBall_subset_closedBall (show R ≤ 2*R by linarith)).trans hin)
    have hosc (y) (hy : y ∈ ball x (t*R)) :
        ‖Jet.d2 u y - Jet.d2 u x‖ ≤ D*(4*‖Jet.d2 u x‖)*t^ν := by
      have hy' : ‖y-x‖/R ≤ t := (div_le_iff₀ hR).mpr
        (by simpa only [dist_eq_norm] using (mem_ball.mp hy).le)
      exact (ho y (hsub hy)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hy' hν.le) (by positivity))
    have ha := interior_interpolation (mul_pos ht hR) (by positivity)
      (fun y hy => hu y (hsub' hy)) (fun y hy => hv y (ball_subset_closedBall (hsub' hy))) hosc
    have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg (innerDepth x))
    have he : innerDepth x ^ 2 * (128 * (1/(t*R)^2 + D*(4*‖Jet.d2 u x‖)*t^ν)) =
        512/t^2 + 512*D*t^ν*(innerDepth x ^2 * ‖Jet.d2 u x‖) := by
      unfold R
      field_simp
      ring
    rw [he] at hb
    have hc := mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg (sq_nonneg (innerDepth x)) (norm_nonneg (Jet.d2 u x)))
    rw [show 1024/t^2 = 2*(512/t^2) by ring]
    linarith only [hb,hc]
  intro z hz
  have hz' : z ∈ closedBall (0:V) (3/4) :=
    closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 3/4) hz
  have hd : 1/4 ≤ innerDepth z := by unfold innerDepth; linarith [mem_closedBall_zero_iff.mp hz]
  have hn := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd 2)
    (norm_nonneg (Jet.d2 u z))).trans ((hpeak z hz').trans hbound)
  rw [show 16384/t^2 = 16*(1024/t^2) by ring]
  linarith only [hn]


variable {d : Type*} [Fintype d]
local notation "E" => EuclideanSpace ℝ d

/-- The two output estimates in EKOnUnit. The constant is fixed before
the solution. Only local scaled decay in terms of the individual Hessian
maximum is required. -/
theorem ek_weighted {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    ∃ D' : ℝ, 0 < D' ∧
    ∀ {u : E → ℝ}, (∀ y ∈ closedBall (0:E) 1, |u y| ≤ 1) →
      (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x) →
      (∀ (x : E) (R M : ℝ), 0 < R → 0 ≤ M →
        closedBall x (2*R) ⊆ ball 0 1 → (∀ y ∈ closedBall x R, ‖Jet.d2 u y‖ ≤ M) →
        ∀ y ∈ closedBall x R, ‖Jet.d2 u y - Jet.d2 u x‖ ≤ D*M*(‖y-x‖/R)^ν) →
      ‖Jet.d2 u 0‖ ≤ D' ∧
      ∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 u y - Jet.d2 u 0‖ ≤ D'*‖y‖^ν := by
  obtain ⟨t,ht,ht',hsmall⟩ := small_interpolation_scale (D:=D) hν
  let B := 16384/t^2
  have hb : 0 < B := by unfold B; positivity
  let D' := B + (D+2)*B*(4:ℝ)^ν
  have hD' : (D+2)*B*(4:ℝ)^ν ≤ D' := le_add_of_nonneg_left hb.le
  have hB : B ≤ D' := le_add_of_nonneg_right (by positivity)
  refine ⟨D',hb.trans_le hB,?_⟩
  intro f hv hu hlocal
  have hm := weighted_interpolation hD hν ht ht' hsmall hv hu hlocal
  have hz : ‖Jet.d2 f 0‖ ≤ B := hm _ (mem_closedBall_self (by norm_num))
  refine ⟨hz.trans hB,?_⟩
  intro y hy
  have he : (D+2)*B*((4:ℝ)*‖y‖)^ν ≤ D'*‖y‖^ν := by
    rw [Real.mul_rpow (by norm_num) (norm_nonneg y),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD' (by positivity)
  refine le_trans ?_ he
  rcases le_or_gt ‖y‖ (1/4) with hnear|hfar
  · have h := hlocal 0 (1/4) B (by norm_num) hb.le
      (closedBall_subset_ball (by norm_num)) (fun z hz =>
        hm z (closedBall_subset_closedBall (by norm_num : (1:ℝ)/4 ≤ 1/2) hz))
      y (mem_closedBall_zero_iff.mpr hnear)
    rw [sub_zero, show ‖y‖ / (1/4:ℝ) = 4*‖y‖ by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) hb.le) (by positivity))
  · have hh : 1 ≤ ((4:ℝ)*‖y‖)^ν := Real.one_le_rpow (by linarith) hν.le
    have hm' : ‖Jet.d2 f y‖ ≤ B := hm _ (ball_subset_closedBall hy)
    refine (norm_sub_le (Jet.d2 f y) (Jet.d2 f 0)).trans ((add_le_add hm' hz).trans ?_)
    exact le_trans (by nlinarith [mul_pos hD hb] : B+B ≤ (D+2)*B)
      (le_mul_of_one_le_right (by positivity) hh)

end MAKH.Frozen
