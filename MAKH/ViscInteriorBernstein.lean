module

public import MAKH.ViscInteriorBarrier
public import MAKH.ViscInteriorShift

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set Metric Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] {G : Matrix d d ℝ → ℝ}
    {w u : V → ℝ} {x h : V} {ε M Q l L : ℝ}

private theorem impossible_peak {r n D b : ℝ}
    (hl : 0 < l) (hr : 0 < r) (hd : 0 < D) (hq : 0 < Q)
    (hK : 576*L*n^2 < l*Q) (hlo : Q*r^2 ≤ b*D^2)
    (hhi : l*b^2 ≤ r^2*n*(16*L*(36*(Q*r^2)/D^4*n))) : False := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hl.le
  have ht := mul_lt_mul_of_pos_right hK (show 0 < Q*r^4 by positivity)
  have hz := mul_le_mul_of_nonneg_right hhi (pow_nonneg hd.le 4)
  have he : r^2*n*(16*L*(36*(Q*r^2)/D^4*n))*D^4 = 576*L*n^2*(Q*r^4) := by
    field_simp
    ring
  rw [he] at hz
  linarith only [h,ht,hz]

omit [InnerProductSpace ℝ V] in
theorem shift_in_domain {x h : V} (hx : x ∈ closedBall (0:V) (1/4))
    (hh : h ∈ closedBall (0:V) (1/8)) :
    x+h ∈ closedBall (0:V) (3/8) ∧ x-h ∈ closedBall (0:V) (3/8) := by
  have ha : ‖x‖ + ‖h‖ ≤ 3/8 := by
    linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hh]
  exact ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ha),
    mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans ha)⟩

private theorem peak_upper (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hG : UnitOperator l L G)
    (hs : Perron.IsSupersolution e G u)
    (hw : ContDiff ℝ 2 w)
    (hsub : ∀ y ∈ closedBall (0:V) (3/8), 0 ≤ G (hessian e w y))
    (hx : x ∈ ball (0:V) (1/4)) (hh : h ∈ ball (0:V) (1/8))
    (hsize : |w (x+h)-w (x-h)| ≤ 8)
    (hq : 0 < Q) (he : energy w u ε x h * (depth x)^2 = Q*‖h‖^2)
    (hb : ∀ y ∈ closedBall (0:V) (1/4), energy w u ε y h * (depth y)^2 ≤ Q*‖h‖^2) :
    l * (fderiv ℝ ((fun z => w (h+z)) - (fun z => w (-h+z))) x h)^2 ≤
      ‖h‖^2 * Fintype.card d *
        (16*L*(36*(Q*‖h‖^2)/(depth x)^4 * Fintype.card d)) := by
  let f := fun z => w (h+z)
  let g := fun z => w (-h+z)
  have hf : ContDiffAt ℝ 2 f x := (hw.comp (contDiff_const.add contDiff_id)).contDiffAt
  have hg : ContDiffAt ℝ 2 g x := (hw.comp (contDiff_const.add contDiff_id)).contDiffAt
  obtain ⟨hp,hn⟩ := shift_in_domain (ball_subset_closedBall hx) (ball_subset_closedBall hh)
  have hf' : 0 ≤ G (hessian e f x) := by
    rw [translated_hessian e w h,add_comm]
    exact hsub _ hp
  have hg' : 0 ≤ G (hessian e g x) := by
    rw [translated_hessian e w (-h),add_comm,← sub_eq_add_neg]
    exact hsub _ hn
  have hfg : |f x-g x| ≤ 8 := by
    unfold f g
    rwa [add_comm h x,add_comm (-h) x,← sub_eq_add_neg]
  obtain ⟨P,hP,hmat,hpx,hpy⟩ := depth_barrier e hx (show 0 ≤ Q*‖h‖^2 by positivity)
  have hen (y : V) : energy w u ε y h = mixed f g y - u y - ε := by
    rw [mixed_apply]
    unfold energy f g
    rw [add_comm h y,add_comm (-h) y,← sub_eq_add_neg]
  have htouch : IsLocalMin (u-(mixed f g-P)) x := by
    have heq := mul_right_cancel₀ (sq_pos_of_pos (depth_pos hx)).ne' (he.trans hpx.symm)
    rw [hen] at heq
    filter_upwards [hpy,isOpen_ball.mem_nhds hx] with y hy hy'
    have hyq := le_of_mul_le_mul_right
      ((hb y (ball_subset_closedBall hy')).trans hy) (sq_pos_of_pos (depth_pos hy'))
    rw [hen] at hyq
    simp only [Pi.sub_apply]
    linarith only [heq,hyq]
  have ht := hs x (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hx)
    (mixed f g-P) ((mixed_smooth hf hg).sub hP.contDiffAt) htouch
  exact mixed_estimate e hl hG hf hg hf' hg' hfg hP.contDiffAt
    (by positivity : 0 ≤ 36*(Q*‖h‖^2)/(depth x)^4) hmat ht h

/-- A maximum of the weighted quotient yields incompatible inequalities
by moving the shift and the centre separately. -/
theorem bernstein_bound [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hG : UnitOperator l L G) (hs : Perron.IsSupersolution e G u)
    (hc : ContinuousOn u (ball 0 1)) (hu : ∀ y ∈ ball (0:V) 1, |u y| ≤ 1)
    (hw : ContDiff ℝ 2 w) (hm : 0 < M)
    (hlip : ∀ x y, |w x-w y| ≤ M * ‖x-y‖)
    (hgrad : ∀ x, ‖fderiv ℝ w x‖ ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hsub : ∀ y ∈ closedBall (0:V) (3/8), 0 ≤ G (hessian e w y) ∧ |w y - u y| ≤ ε/2)
    {K : ℝ} (hk : 512 < K) (hk' : M^2 < K)
    (hK : 576*L*(Fintype.card d:ℝ)^2 < l*K)
    (hx : x ∈ closedBall (0:V) (1/4)) (hh : h ∈ closedBall (0:V) (1/8)) :
    energy w u ε x h * (depth x)^2 ≤ K * ‖h‖^2 := by
  have hmem : closedBall (0:V) (1/4) ⊆ ball (0:V) 1 := closedBall_subset_ball (by norm_num)
  have hwm (z) (hz : z ∈ closedBall (0:V) (3/8)) : |w z| ≤ 2 := by
    obtain ⟨a,b⟩ := abs_le.mp (hsub z hz).2
    obtain ⟨c,d⟩ := abs_le.mp (hu z (closedBall_subset_ball (by norm_num : (3:ℝ)/8 < 1) hz))
    rw [abs_le]
    constructor <;> linarith
  have hcz : ContinuousOn (Function.uncurry (energy w u ε))
      (closedBall (0:V) (1/4) ×ˢ closedBall (0:V) (1/8)) := by
    have hcu : ContinuousOn (fun z : V × V => u z.1)
        (closedBall (0:V) (1/4) ×ˢ closedBall (0:V) (1/8)) :=
      hc.comp continuous_fst.continuousOn (fun _ hz => hmem hz.1)
    have hcw := hw.continuous
    have ht : Continuous (fun z : V × V => couple (w (z.1+z.2)) (w (z.1-z.2))) := by
      unfold couple;fun_prop
    exact (ht.continuousOn.sub hcu).sub continuousOn_const
  have hzero (y : V) (hy : y ∈ closedBall (0:V) (1/4)) : energy w u ε y 0 < 0 := by
    have hy' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/4 ≤ 3/8) hy
    simp only [energy,couple,add_zero,sub_zero,sub_self]
    linarith only [he,(abs_le.mp (hsub y hy').2).2]
  have hb (y) (hy : y ∈ closedBall (0:V) (1/4)) (k) (hk : k ∈ closedBall (0:V) (1/8)) :
      energy w u ε y k ≤ 8 ∧ |w (y+k)-w (y-k)| ≤ 8 := by
    obtain ⟨hp,hn⟩ := shift_in_domain hy hk
    obtain ⟨a,b⟩ := abs_le.mp (hwm _ hp)
    obtain ⟨c,d⟩ := abs_le.mp (hwm _ hn)
    have hi : |w (y+k)-w (y-k)| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    refine ⟨?_,hi.trans (by norm_num)⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hsq
    unfold energy couple
    linarith only [hsq,b,d,(abs_le.mp (hu y (hmem hy))).1,he]
  by_contra! hbad
  obtain ⟨y,k,Q,hy,hk₀,hne,hq,hye,hbound⟩ := bernstein_peak _ hk hcz hzero
    (fun y hy k hk => (hb y hy k hk).1) hx hh hbad
  have h₀ : 0 < Q := by linarith only [hk,hq]
  have hlo := shift_lower hw hm hlip hgrad hy hk₀ (hk'.trans hq) hye
    (hbound y (ball_subset_closedBall hy))
  have hhi := peak_upper e hl hG hs hw (fun y hy => (hsub y hy).1) hy hk₀
    (hb y (ball_subset_closedBall hy) k (ball_subset_closedBall hk₀)).2 h₀ hye
    (fun y hy => hbound y hy k (ball_subset_closedBall hk₀))
  exact impossible_peak hl (norm_pos_iff.mpr hne) (depth_pos hy) h₀
    (hK.trans (mul_lt_mul_of_pos_left hq hl)) hlo hhi

end MAKH.ViscInterior
