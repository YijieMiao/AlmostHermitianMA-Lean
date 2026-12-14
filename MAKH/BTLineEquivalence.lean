module

public import MAKH.BTLineMeasure

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E]

/-- On an open ball, bounded psh functions defined by circular submeans
are exactly the smooth decreasing limits on all smaller concentric balls.
This equivalence is independent of any Monge–Ampère equation. -/
theorem line_iff_decreasing (hJ : ∀ X, J (J X) = -X)
    (hb : ∃ B : ℝ, ∀ y ∈ ball z R, |u y| ≤ B) :
    UpperSemicontinuousOn u (ball z R) ∧ LineSubmean J u (ball z R) ↔
      ∀ r : ℝ, 0 < r → r < R → DecreasingPSH J z r u := by
  refine ⟨fun h _ hr hrR => decreasing_of_submean hJ h.1 hb h.2 hr hrR,?_⟩
  intro h
  constructor
  · intro y hy
    apply upperSemicontinuousWithinAt_iff.mpr
    intro c hc
    obtain ⟨r,hr,hrR⟩ := exists_between (mem_ball.mp hy)
    obtain ⟨w,hw,ha,ht⟩ := h r (dist_nonneg.trans_lt hr) hrR
    have hy' : y ∈ closedBall z r := mem_closedBall.mpr hr.le
    obtain ⟨k,hk⟩ := ((ht y hy').eventually (gt_mem_nhds hc)).exists
    have hc' : ∀ᶠ a in 𝓝 y, w k a < c := (hw k y hy').1.continuousAt.eventually
      (gt_mem_nhds hk)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hc',closedBall_mem_nhds_of_mem (mem_ball.mpr hr)] with a hac har
    have hl : u a ≤ w k a :=
      le_of_tendsto (ht a har) ((eventually_ge_atTop k).mono fun _ hi => ha a har hi)
    exact hl.trans_lt hac
  · intro y X hmem
    let f := fun a : ℂ => dist (y + spin J a X) z
    have hc : Continuous f := by unfold f spin; fun_prop
    obtain ⟨a,ha,hm⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
      (nonempty_closedBall.mpr zero_le_one) hc.continuousOn
    have ha' : f a < R := mem_ball.mp (hmem _ (mem_closedBall_zero_iff.mp ha))
    obtain ⟨r,hr,hrR⟩ := exists_between ha'
    have hpos : 0 ≤ f a := dist_nonneg
    obtain ⟨B,hB⟩ := hb
    have hh := (h r (hpos.trans_lt hr) hrR).line_submean hJ
      ⟨B,fun x hx => hB x (closedBall_subset_ball hrR hx)⟩
    exact hh y X fun b hb => mem_closedBall.mpr
      ((hm (mem_closedBall_zero_iff.mpr hb)).trans hr.le)

end MAKH.BT
