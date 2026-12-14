module

public import MAKH.PerronStability

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V} {g : V → ℝ}

omit [FiniteDimensional ℝ V] [Nonempty d] in
/-- A failed lower test produces a smooth local subsolution above u
at x and strictly below u on the surrounding sphere. -/
theorem lower_bump (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (hx : x ∈ ball (0:V) 1) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMin (u-q) x) (hpos : 0 < G (hessian e q x)) :
    ∃ (r : ℝ) (w : V → ℝ), 0 < r ∧ closedBall x r ⊆ ball (0:V) 1 ∧
      (∀ y ∈ closedBall x r, ContDiffAt ℝ 2 w y ∧ 0 < G (hessian e w y)) ∧
      (∀ y, dist y x = r → w y < u y) ∧ u x < w x := by
  have hm' : IsLocalMax (-u - -q) x := by
    filter_upwards [hm] with y hy
    change u x - q x ≤ u y - q y at hy
    change -u y - -q y ≤ -u x - -q x
    linarith only [hy]
  have hneg : -G (-hessian e (-q) x) < 0 := by
    rw [hessian_neg, neg_neg]
    exact neg_lt_zero.mpr hpos
  obtain ⟨r,δ,P,hr,hδ,hin,hP,hsep⟩ := strict_upper_test e
    (hG.comp continuous_neg).neg hx (q := -q) hq.neg hm' hneg
  let c := u x + P x + δ/2
  refine ⟨r,fun y ↦ (-P) y + c,hr,hin,?_,?_,?_⟩
  · intro y hy
    have h : -G (-hessian e P y) < 0 := (hP y hy).2
    refine ⟨(hP y hy).1.neg.add contDiffAt_const,?_⟩
    rw [hessian_translate, hessian_neg]
    exact neg_neg_iff_pos.mp h
  · intro y hy
    have h := hsep y hy
    simp only [Pi.neg_apply,c] at h ⊢
    linarith only [h,hδ]
  · simp only [Pi.neg_apply,c]
    linarith only [hδ]

/-- Replace the subsolution by its maximum with the bump inside a ball. -/
def patch (u w : V → ℝ) (x : V) (r : ℝ) (z : V) : ℝ :=
  if dist z x < r then max (u z) (w z) else u z

omit [FiniteDimensional ℝ V] [Nonempty d] [DecidableEq d] [Fintype d] [InnerProductSpace ℝ V] in
theorem patch_outside {w : V → ℝ} {r : ℝ}
    (hc : ContinuousOn u (closedBall 0 1))
    (hin : closedBall x r ⊆ ball (0:V) 1)
    (hw : ∀ z ∈ closedBall x r, ContinuousAt w z)
    (hb : ∀ z, dist z x = r → w z < u z)
    {z : V} (hz : r ≤ dist z x) : patch u w x r =ᶠ[𝓝 z] u := by
  rcases hz.eq_or_lt with h | h
  · have hx' := mem_closedBall.mpr h.ge
    have hc' := hc.continuousAt (closedBall_mem_nhds_of_mem (hin hx'))
    filter_upwards [(hw z hx').eventually_lt hc' (hb z h.symm)] with y hy
    simp only [patch, max_eq_left hy.le, ite_self]
  · have hd : ContinuousAt (fun y ↦ dist y x) z := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hd h] with y hy
    exact ite_eq_right hy.not_gt

omit [FiniteDimensional ℝ V] [Nonempty d] [DecidableEq d] in
theorem patch_candidate (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l*N.trace ≤ G (P+N)-G P)
    {w : V → ℝ} {r : ℝ} (hu : Candidate e G g u)
    (hin : closedBall x r ⊆ ball (0:V) 1)
    (hw : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 w y ∧ 0 < G (hessian e w y))
    (hb : ∀ y, dist y x = r → w y < u y) :
    Candidate e G g (patch u w x r) := by
  have hout {z : V} (hz : r ≤ dist z x) : patch u w x r =ᶠ[𝓝 z] u :=
    patch_outside hu.1 hin (fun y hy ↦ (hw y hy).1.continuousAt) hb hz
  have hIn (y) (hy : dist y x < r) :
      patch u w x r =ᶠ[𝓝 y] (fun z ↦ max (u z) (w z)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hy)] with z hz'
    exact ite_eq_left (mem_ball.mp hz')
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rcases lt_or_ge (dist y x) r with hi|ho
    · have hc := (hu.1 y hy).sup
        ((hw y (mem_closedBall.mpr hi.le)).1.continuousAt.continuousWithinAt)
      exact hc.congr_of_eventuallyEq ((hIn y hi).filter_mono nhdsWithin_le_nhds)
        (hIn y hi).eq_of_nhds
    · exact (hu.1 y hy).congr_of_eventuallyEq
        ((hout ho).filter_mono nhdsWithin_le_nhds) (hout ho).eq_of_nhds
  · intro y hy
    have hnot : r ≤ dist y x := by
      by_contra! h
      have hiy : ‖y‖ < 1 := by simpa using hin (mem_closedBall.mpr h.le)
      exact hiy.ne hy
    rw [(hout hnot).eq_of_nhds]
    exact hu.2.1 y hy
  · intro y hy q hq hm
    rcases lt_or_ge (dist y x) r with hi|ho
    · have hmax := hm.congr ((hIn y hi).sub (EventuallyEq.rfl (f := q)))
      rcases le_total (w y) (u y) with h | h
      · apply hu.2.2 y hy q hq
        filter_upwards [hmax] with z hz
        change max (u z) (w z) - q z ≤ max (u y) (w y) - q y at hz
        rw [max_eq_left h] at hz
        exact (sub_le_sub (le_max_left _ _) le_rfl).trans hz
      · have hp := hw y (mem_closedBall.mpr hi.le)
        apply classical_upper e hl hell hp.1 hp.2.le hq
        filter_upwards [hmax] with z hz
        change max (u z) (w z) - q z ≤ max (u y) (w y) - q y at hz
        rw [max_eq_right h] at hz
        exact (sub_le_sub (le_max_right _ _) le_rfl).trans hz
    · exact hu.2.2 y hy q hq (hm.congr ((hout ho).sub (EventuallyEq.rfl (f := q))))

omit [FiniteDimensional ℝ V] [Nonempty d] in
/-- The improvement step in Perron's method. A continuous candidate
which fails a lower test admits a strictly larger candidate at that point. -/
theorem lift_candidate (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (hl : 0 < l) (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l*N.trace ≤ G (P+N)-G P)
    (hu : Candidate e G g u) (hx : x ∈ ball (0:V) 1)
    (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMin (u-q) x) (hpos : 0 < G (hessian e q x)) :
    ∃ f, Candidate e G g f ∧ (∀ y, u y ≤ f y) ∧ u x < f x := by
  obtain ⟨r,w,hr,hin,hw,hb,hit⟩ := lower_bump e hG hx hq hm hpos
  refine ⟨patch u w x r, patch_candidate e hl hell hu hin hw hb, ?_, ?_⟩
  · intro y
    unfold patch
    split
    · exact le_max_left _ _
    · exact le_rfl
  · rw [patch,dist_self,ite_eq_left hr]
    exact hit.trans_le (le_max_right _ _)

/-- The actual envelope satisfies the lower tests, by the preceding
improvement and the supremum property. -/
theorem envelope_supersolution (e : OrthonormalBasis d ℝ V) (hG : Continuous G)
    (hconc : ConcaveOn ℝ univ G) (hz : G 0 = 0) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l*N.trace ≤ G (P+N)-G P)
    (hg : ContinuousOn g (sphere 0 1)) : IsSupersolution e G (envelope e G g) := by
  have he : Candidate e G g (envelope e G g) :=
    ⟨envelope_continuous hl hell hz hg hconc e,
      fun y hy ↦ (envelope_boundary hl hell hz hg e y hy).ge,
      envelope_subsolution e hG hl hell hz hg⟩
  intro x hx q hq hm
  by_contra! hpos
  obtain ⟨f,hf,_,hlt⟩ := lift_candidate e hG hl hell he hx hq hm hpos
  exact hlt.not_ge (le_envelope hl hell hz hg hf (ball_subset_closedBall hx))

/-- MA §4.1, continuous Dirichlet data. A normalized autonomous concave
elliptic operator admits a continuous viscosity solution on the unit ball.
No comparison principle for two nonsmooth functions is an input. -/
theorem dirichlet (e : OrthonormalBasis d ℝ V) (G : Matrix d d ℝ → ℝ) (g : V → ℝ)
    (hG : Continuous G) (hconc : ConcaveOn ℝ univ G) (hz : G 0 = 0) {l : ℝ} (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l*N.trace ≤ G (P+N)-G P)
    (hg : ContinuousOn g (sphere 0 1)) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → g y = v y) ∧ IsSubsolution e G v ∧ IsSupersolution e G v :=
  ⟨envelope e G g, envelope_continuous hl hell hz hg hconc e,
    envelope_boundary hl hell hz hg e, envelope_subsolution e hG hl hell hz hg,
    envelope_supersolution e hG hconc hz hl hell hg⟩

end MAKH.Perron
