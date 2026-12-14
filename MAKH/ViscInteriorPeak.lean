module

public import MAKH.ViscInteriorGradient

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology

variable {V : Type*} [NormedAddCommGroup V]

def depth (x : V) := (1:ℝ)/16 - ‖x‖^2

theorem depth_pos {x : V} (hx : x ∈ ball (0:V) (1/4)) : 0 < depth x := by
  unfold depth
  nlinarith only [mem_ball_zero_iff.mp hx,norm_nonneg x]

theorem depth_le_one (x : V) : depth x ≤ 1 := by
  unfold depth
  linarith only [sq_nonneg ‖x‖]

/-- Weighted maximization with a strict error margin at zero shift.
Both the centre and the shift are interior at a large positive maximum. -/
theorem bernstein_peak [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Y : V → V → ℝ) {K : ℝ} (hk : 512 < K)
    (hc : ContinuousOn (Function.uncurry Y)
      (closedBall (0:V) (1/4) ×ˢ closedBall (0:V) (1/8)))
    (h0 : ∀ x ∈ closedBall (0:V) (1/4), Y x 0 < 0)
    (hb : ∀ x ∈ closedBall (0:V) (1/4), ∀ h ∈ closedBall (0:V) (1/8), Y x h ≤ 8)
    {p t : V} (hp : p ∈ closedBall (0:V) (1/4)) (ht : t ∈ closedBall (0:V) (1/8))
    (hbad : K*‖t‖^2 < Y p t * (depth p)^2) :
    ∃ (x h : V) (Q : ℝ), x ∈ ball (0:V) (1/4) ∧ h ∈ ball (0:V) (1/8) ∧
      h ≠ 0 ∧ K < Q ∧ Y x h * (depth x)^2 = Q*‖h‖^2 ∧
      ∀ y ∈ closedBall (0:V) (1/4), ∀ k ∈ closedBall (0:V) (1/8),
        Y y k * (depth y)^2 ≤ Q*‖k‖^2 := by
  let B := closedBall (0:V) (1/4) ×ˢ closedBall (0:V) (1/8)
  let R := fun z : V × V => max 0 (Y z.1 z.2) * (depth z.1)^2 / ‖z.2‖^2
  have hrc : ContinuousOn R B := by
    intro z hz
    by_cases he : z.2 = 0
    · have ht' : Y z.1 z.2 < 0 := by rw [he];exact h0 _ hz.1
      refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (by simp [R,max_eq_left ht'.le])
      filter_upwards [(hc z hz).eventually (gt_mem_nhds ht')] with z' hz'
      change Y z'.1 z'.2 < 0 at hz'
      simp [R,max_eq_left hz'.le]
    have h₁ : ContinuousWithinAt (fun z : V × V => max 0 (Y z.1 z.2)) B z :=
      continuousWithinAt_const.max (hc z hz)
    exact (h₁.mul (show Continuous (fun z : V × V => (depth z.1)^2) by
      unfold depth;fun_prop).continuousWithinAt).div
        (by fun_prop) (pow_ne_zero _ (norm_ne_zero_iff.mpr he))
  have hk' : 0 < K := by linarith only [hk]
  have hr : K < R (p,t) := by
    have hne : t ≠ 0 := by
      intro he
      subst t
      simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hbad
      exact hbad.not_ge (mul_nonpos_of_nonpos_of_nonneg (h0 p hp).le (sq_nonneg _))
    exact (lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))).mpr
      (hbad.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have hcomp : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨x,h⟩,⟨hx,hh⟩,hm⟩ := hcomp.exists_isMaxOn ⟨(p,t),hp,ht⟩ hrc
  let Q := R (x,h)
  have hq : K < Q := hr.trans_le (hm (show (p,t) ∈ B from ⟨hp,ht⟩))
  have hq' := hk'.trans hq
  have hn : h ≠ 0 := by
    intro he
    simp [Q,R,he] at hq'
  have hy : 0 < Y x h := by
    by_contra! hy'
    simp [Q,R,max_eq_left hy'] at hq'
  have he : Y x h * (depth x)^2 = Q*‖h‖^2 := by
    simp only [Q,R,max_eq_right hy.le]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  have hix : x ∈ ball (0:V) (1/4) := by
    apply mem_ball_zero_iff.mpr
    rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with h|h
    · exact h
    have hd : depth x = 0 := by norm_num [depth,h]
    rw [hd,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at he
    exact False.elim ((mul_pos hq' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).ne he)
  have hih : h ∈ ball (0:V) (1/8) := by
    apply mem_ball_zero_iff.mpr
    rcases (mem_closedBall_zero_iff.mp hh).lt_or_eq with h'|h'
    · exact h'
    have hle := mul_le_mul (hb x hx h hh)
      (pow_le_pow_left₀ (depth_pos hix).le (depth_le_one x) 2) (sq_nonneg _) (by norm_num)
    rw [he,h'] at hle
    linarith only [hle,hk,hq]
  refine ⟨x,h,Q,hix,hih,hn,hq,he,?_⟩
  intro y hys k hks
  by_cases hke : k = 0
  · subst k
    exact (mul_nonpos_of_nonpos_of_nonneg (h0 y hys).le (sq_nonneg _)).trans
      (mul_nonneg hq'.le (sq_nonneg _))
  have ht' : R (y,k) ≤ Q := hm (show (y,k) ∈ B from ⟨hys,hks⟩)
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg _)).trans
    ((div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hke))).mp ht')

end MAKH.ViscInterior
