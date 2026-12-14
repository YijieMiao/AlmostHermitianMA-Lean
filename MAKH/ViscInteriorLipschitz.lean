module

public import MAKH.ViscInteriorExclude

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set Metric Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] [FiniteDimensional ℝ V]
    {G : Matrix d d ℝ → ℝ} {u w : V → ℝ} {x y p : V} {l L K : ℝ}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem inside (hk : 64 ≤ K) (hp : p ∈ ball (0:V) (1/2))
    (hx : x ∈ closedBall (0:V) (3/4)) (hy : y ∈ closedBall (0:V) (3/4))
    (h : 256*‖x-p‖^2 + radial K (x-y) ≤ 3) :
    x ∈ ball (0:V) (3/4) ∧ y ∈ ball (0:V) (3/4) := by
  have hxy : ‖x-y‖ ≤ 2 := (norm_sub_le x y).trans (by
    linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy])
  have ht : 32*‖x-y‖ ≤ radial K (x-y) := by
    unfold radial
    have hn := mul_nonneg (norm_nonneg (x-y)) (sub_nonneg.mpr hxy)
    linarith only [hn,mul_le_mul_of_nonneg_right hk
      (show 0 ≤ ‖x-y‖-‖x-y‖^2/4 by nlinarith only [hn,norm_nonneg (x-y)])]
  have hxp : ‖x-p‖ < 1/8 := by
    by_contra! hge
    nlinarith only [h,ht,norm_nonneg (x-y),hge]
  have hb : ‖x‖ < 5/8 := by
    linarith only [hxp,mem_ball_zero_iff.mp hp,norm_le_norm_sub_add x p]
  constructor
  · exact mem_ball_zero_iff.mpr (by linarith only [hb])
  · apply mem_ball_zero_iff.mpr
    have hn := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at hn
    linarith only [h,ht,hb,hn,sq_nonneg ‖x-p‖]

private theorem diagonal_bound (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hG : UnitOperator l L G)
    (hk : 64 ≤ K)
    (hK : L * ((2*256+1) * Fintype.card d) * Fintype.card d < l * (2*K))
    (hc : ContinuousOn u (ball 0 1)) (hu : Perron.IsSupersolution e G u)
    (hb : ∀ x ∈ ball (0:V) 1, |u x| ≤ 1)
    {ε : ℝ} (_hε : 0 < ε) (_hε' : ε ≤ 1)
    (hw : ∀ x ∈ closedBall (0:V) (3/4), ContDiffAt ℝ 2 w x ∧
      0 ≤ G (hessian e w x) ∧ |w x - u x| < ε)
    (hp : p ∈ ball (0:V) (1/2)) :
    ∀ t ∈ ball (0:V) (1/2), w p - u t - radial K (p-t) ≤ ε := by
  let B := closedBall (0:V) (3/4)
  have hB : B ⊆ ball (0:V) 1 := closedBall_subset_ball (by norm_num)
  have hB' : ball (0:V) (1/2) ⊆ B :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  let F := w - Perron.quad p 256
  let Z := fun z : V × V => F z.1 - u z.2 - radial K (z.1-z.2)
  have hcw : ContinuousOn w B := fun x hx => (hw x hx).1.continuousAt.continuousWithinAt
  have hcf : ContinuousOn F B :=
    hcw.sub (Perron.quad_smooth _ _).continuous.continuousOn
  have hcz : ContinuousOn Z (B ×ˢ B) :=
    ((hcf.comp continuous_fst.continuousOn (fun _ (h : _ ∈ B ×ˢ B) => h.1)).sub
      ((hc.mono hB).comp continuous_snd.continuousOn (fun _ (h : _ ∈ B ×ˢ B) => h.2))).sub
        ((radial_continuous K).comp (continuous_fst.sub continuous_snd)).continuousOn
  have hcomp : IsCompact B := isCompact_closedBall _ _
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hcomp.prod hcomp).exists_isMaxOn
    ⟨(p,p),hB' hp,hB' hp⟩ hcz
  have hmax : Z (x,y) ≤ ε := by
    by_contra! hbad
    have hsmall : 256*‖x-p‖^2 + radial K (x-y) ≤ 3 := by
      change ε < w x - 256 * ‖x-p‖^2 - u y - radial K (x-y) at hbad
      linarith only [hbad,_hε,_hε',(abs_lt.mp (hw x hx).2.2).2,
        (abs_le.mp (hb x (hB hx))).2,(abs_le.mp (hb y (hB hy))).1]
    obtain ⟨hix,hiy⟩ := inside hk hp hx hy hsmall
    have hloc : IsLocalMax Z (x,y) := hm.isLocalMax (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (closedBall_mem_nhds_of_mem hix) (closedBall_mem_nhds_of_mem hiy))
    have he : x = y := exclude_off_diagonal e hl hG (by norm_num : (0:ℝ) ≤ 256)
      hK (hw x hx).1 (hw x hx).2.1 hu (hB hy) hloc
    subst y
    simp only [Z,F,Pi.sub_apply,Perron.quad,radial,sub_self,norm_zero] at hbad
    linarith only [hbad,(abs_lt.mp (hw x hx).2.2).2,sq_nonneg ‖x-p‖]
  intro t ht
  have hpt : Z (p,t) ≤ ε := (show Z (p,t) ≤ Z (x,y) from hm ⟨hB' hp,hB' ht⟩).trans hmax
  simpa [Z,F,Perron.quad] using hpt

variable [Nonempty d]

/-- A universal interior Lipschitz estimate, even for solutions defined and
continuous only in the open unit ball. The constant is chosen before both
the operator and the solution. -/
theorem viscosity_lipschitz (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
        Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
        ∀ p ∈ ball (0:V) (1/2), ∀ t ∈ ball (0:V) (1/2), |u p - u t| ≤ K * ‖p-t‖ := by
  let D := L * ((2*256+1) * Fintype.card d) * Fintype.card d
  have hLp := hl.trans_le hL
  have hd : 0 ≤ D := by unfold D; positivity
  let K := 64 + D/l
  have hk : 64 ≤ K := le_add_of_nonneg_right (div_nonneg hd hl.le)
  have hk' : 0 < K := by linarith only [hk]
  have hK : D < l * (2*K) := by
    unfold K
    linarith only [hl,hd,mul_div_cancel₀ D hl.ne']
  refine ⟨K,hk',fun G hG u hc hs hu hb => ?_⟩
  have hup (p) (hp : p ∈ ball (0:V) (1/2)) (t) (ht : t ∈ ball (0:V) (1/2)) :
      u p - u t ≤ K * ‖p-t‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let a := min 1 (ε/2)
    have ha : 0 < a := lt_min one_pos (half_pos hε)
    obtain ⟨w,hw⟩ := smooth_approx e hl hL hG hc hs (closedBall 0 (3/4))
      (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _) a ha
    have h := diagonal_bound e hl hG hk hK hc hu hb ha (min_le_left _ _) hw hp t ht
    have hp' : p ∈ closedBall (0:V) (3/4) :=
      closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 3/4) (ball_subset_closedBall hp)
    have hr : radial K (p-t) ≤ K*‖p-t‖ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hk'.le
    linarith only [h,(abs_lt.mp (hw p hp').2.2).1,hr,show a ≤ ε/2 from min_le_right _ _]
  intro p hp t ht
  rw [abs_sub_le_iff]
  exact ⟨hup p hp t ht,by rw [norm_sub_rev]; exact hup t ht p hp⟩

end MAKH.ViscInterior
