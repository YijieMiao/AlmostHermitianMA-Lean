module

public import MAKH.Projection
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# The relative contact set (MA §2.2)

We write b for the product aε. Slopes lie in the real normed dual.
The definition quantifies over supporting affine functions independently
of the derivative, so equality of their slopes with Dw must be proved.
-/

open Set Filter Topology Metric

namespace MAKH

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : E → ℝ} {x : E} {p : E →L[ℝ] ℝ} {b : ℝ}

/-- Support on the *open* unit ball, with equality at the contact point. -/
def lowerSupports (w : E → ℝ) (x : E) (p : E →L[ℝ] ℝ) : Prop :=
  ∀ y ∈ ball (0 : E) 1, w x + p (y - x) ≤ w y

def contactSet (w : E → ℝ) (b : ℝ) : Set E :=
  {x | x ∈ ball (0 : E) 1 ∧ (∃ p, lowerSupports w x p) ∧ ‖fderiv ℝ w x‖ ≤ b / 2}

theorem support_minimum (hx : x ∈ ball (0 : E) 1) (hp : lowerSupports w x p) :
    IsLocalMin (fun y ↦ w y - p y) x := by
  refine IsMinOn.isLocalMin ?_ (isOpen_ball.mem_nhds hx)
  apply isMinOn_iff.mpr
  intro y hy
  have h := hp y hy
  rw [map_sub] at h
  linarith only [h]

theorem support_slope (hx : x ∈ ball (0 : E) 1) (hp : lowerSupports w x p)
    (hw : DifferentiableAt ℝ w x) : fderiv ℝ w x = p := by
  have h := (support_minimum hx hp).fderiv_eq_zero
  rw [fderiv_fun_sub hw p.differentiableAt, p.fderiv] at h
  exact sub_eq_zero.mp h

/-- Subtracting the supporting linear form leaves the second derivative unchanged. -/
theorem support_hessian (hx : x ∈ ball (0 : E) 1) (hp : lowerSupports w x p)
    (hw : ContDiffAt ℝ 2 w x) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ w) x v v := by
  have he : fderiv ℝ (fun y ↦ w y - p y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ w y - p := by
    filter_upwards [hw.eventually (by simp)] with y hy
    rw [fderiv_fun_sub (hy.differentiableAt (by simp)) p.differentiableAt, p.fderiv]
  have h := Chart.realHessian_nonneg 0 (hw.sub p.contDiff.contDiffAt)
    (support_minimum hx hp) v
  unfold Chart.realHessian at h
  rw [he.fderiv_eq, fderiv_sub_const] at h
  simpa using h

/-- A functional of norm at most b/2 changes by at most b/2 on a unit radius. -/
private theorem slope_bound (hx : ‖x‖ ≤ 1) (hp : ‖p‖ ≤ b / 2) : p x ≤ b / 2 :=
  (le_abs_self _).trans ((p.le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hp))

theorem contact_estimates (hx : x ∈ contactSet w b) (hw : ContDiffAt ℝ 2 w x) :
    (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ w) x v v) ∧
      ‖fderiv ℝ w x‖ ≤ b / 2 ∧ w x ≤ w 0 + b / 2 := by
  obtain ⟨hball, ⟨p, hp⟩, hsmall⟩ := hx
  refine ⟨support_hessian hball hp hw, hsmall, ?_⟩
  rw [support_slope hball hp (hw.differentiableAt (by simp))] at hsmall
  have hnorm : ‖x‖ < 1 := by simpa using hball
  have h := hp 0 (mem_ball_self one_pos)
  rw [zero_sub, map_neg] at h
  linarith only [h, slope_bound hnorm.le hsmall]

/-- Minimizing a tilted function on the compact closed ball yields an interior
contact point. The strict gain on the boundary also covers the limiting slope. -/
theorem tilted_minimum [FiniteDimensional ℝ E] (hb : 0 < b)
    (hc : ContinuousOn w (closedBall 0 1)) (hbd : ∀ y, ‖y‖ = 1 → w 0 + b ≤ w y)
    (hp : ‖p‖ ≤ b / 2) : ∃ x ∈ ball (0 : E) 1, lowerSupports w x p := by
  have hz : (0 : E) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨z, hz', hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    ⟨0, hz⟩ (hc.sub p.continuous.continuousOn)
  have hzle : ‖z‖ ≤ 1 := by simpa using hz'
  have hzlt : ‖z‖ < 1 := by
    by_contra! hge
    have h0 : w z - p z ≤ w 0 - p 0 := isMinOn_iff.mp hmin 0 hz
    rw [map_zero] at h0
    linarith only [hb, slope_bound hzle hp, hbd z (le_antisymm hzle hge), h0]
  refine ⟨z, by simpa using hzlt, ?_⟩
  intro y hy
  have h : w z - p z ≤ w y - p y := isMinOn_iff.mp hmin y (ball_subset_closedBall hy)
  rw [map_sub]
  linarith only [h]

/-- The dual ball of slopes is covered by Dw on the contact set. -/
theorem contact_slopes [FiniteDimensional ℝ E] (hb : 0 < b)
    (hc : ContinuousOn w (closedBall 0 1)) (hd : ContDiffOn ℝ 2 w (ball 0 1))
    (hbd : ∀ y, ‖y‖ = 1 → w 0 + b ≤ w y) :
    ball (0 : E →L[ℝ] ℝ) (b / 2) ⊆ (fderiv ℝ w) '' contactSet w b := by
  intro p hp
  have hpn : ‖p‖ < b / 2 := by simpa using hp
  obtain ⟨x, hx, hs⟩ := tilted_minimum hb hc hbd hpn.le
  have he := support_slope hx hs ((hd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt
    (by simp))
  exact ⟨x, ⟨hx, ⟨p, hs⟩, by rw [he]; exact hpn.le⟩, he⟩

/-- The contact set is relatively closed in the open ball: the supporting
slope has already been identified, so only intersections of closed sets remain. -/
theorem measurableSet_contactSet [MeasurableSpace E] [OpensMeasurableSpace E]
    (hd : ContDiffOn ℝ 2 w (ball 0 1)) (b : ℝ) : MeasurableSet (contactSet w b) := by
  let U := ball (0 : E) 1
  have hw : Continuous (fun x : U ↦ w x) :=
    continuousOn_iff_continuous_domRestrict.mp hd.continuousOn
  have hdw : Continuous (fun x : U ↦ fderiv ℝ w x) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  let T : Set U := {x | ‖fderiv ℝ w x‖ ≤ b / 2} ∩
    ⋂ y ∈ U, {x | w x + fderiv ℝ w x (y - x) ≤ w y}
  have ht : IsClosed T := by
    refine (isClosed_le hdw.norm continuous_const).inter (isClosed_biInter fun y _ ↦ ?_)
    exact isClosed_le (hw.add (hdw.clm_apply (continuous_const.sub continuous_subtype_val)))
      continuous_const
  obtain ⟨V, hV, he⟩ := Topology.IsInducing.subtypeVal.image_eq_isClosed_inter_range ht
  have ht' : contactSet w b = Subtype.val '' T := by
    ext z
    constructor
    · rintro ⟨hz, ⟨p, hp⟩, hn⟩
      refine ⟨⟨z, hz⟩, ⟨hn, ?_⟩, rfl⟩
      refine mem_iInter₂.mpr fun y hy ↦ ?_
      change w z + fderiv ℝ w z (y - z) ≤ w y
      rw [support_slope hz hp ((hd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp))]
      exact hp y hy
    · rintro ⟨x, ⟨hn, hs⟩, rfl⟩
      exact ⟨x.property, ⟨fderiv ℝ w x, fun y hy ↦ mem_iInter₂.mp hs y hy⟩, hn⟩
  rw [ht', he, Subtype.range_val]
  exact hV.measurableSet.inter isOpen_ball.measurableSet

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {b : ℝ} {w₀ : E → ℝ} {x : E}

/-- Differentiate the quadratic perturbation explicitly in the real dual norm. -/
theorem contact_gradient (hb : 0 < b) (hw : DifferentiableAt ℝ w₀ x)
    (hx : x ∈ contactSet (fun y ↦ w₀ y + b * ‖y‖ ^ 2) b) :
    ‖fderiv ℝ w₀ x‖ ≤ 5 * b / 2 := by
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul b)
  have hd := (hw.hasFDerivAt.add hq).fderiv
  have hsmall : ‖fderiv ℝ w₀ x + b • (2 • innerSL ℝ x)‖ ≤ b / 2 := by
    rw [← hd]
    exact hx.2.2
  have hx' : ‖x‖ < 1 := by simpa using hx.1
  have hn : ‖b • (2 • innerSL ℝ x)‖ ≤ 2 * b := by
    rw [norm_smul, Real.norm_of_nonneg hb.le, ← Nat.cast_smul_eq_nsmul ℝ,
      norm_smul, innerSL_apply_norm]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hx'.le hb.le]
  calc
    ‖fderiv ℝ w₀ x‖ = ‖(fderiv ℝ w₀ x + b • (2 • innerSL ℝ x)) - b • (2 • innerSL ℝ x)‖ :=
      by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith only [hsmall, hn])

/-- Application with w = w₀ + aε |x|² at a minimum of w₀.
This packages the slope coverage and pointwise bounds preceding the area formula. -/
theorem quadratic_contact [FiniteDimensional ℝ E]
    (hb : 0 < b) (hc : ContinuousOn w₀ (closedBall 0 1))
    (hd : ContDiffOn ℝ 2 w₀ (ball 0 1)) (hmin : IsMinOn w₀ (closedBall 0 1) 0) :
    let f := fun x : E ↦ w₀ x + b * ‖x‖ ^ 2
    ball (0 : E →L[ℝ] ℝ) (b / 2) ⊆ (fderiv ℝ f) '' contactSet f b ∧
      ∀ x ∈ contactSet f b, (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) ∧
      ‖fderiv ℝ w₀ x‖ ≤ 5 * b / 2 ∧ f x ≤ f 0 + b / 2 := by
  let f : E → ℝ := fun x ↦ w₀ x + b * ‖x‖ ^ 2
  have hq : ContDiff ℝ 2 (fun x : E ↦ b * ‖x‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf : ContDiffOn ℝ 2 f (ball 0 1) := hd.add hq.contDiffOn
  have hbd : ∀ y : E, ‖y‖ = 1 → f 0 + b ≤ f y := by
    intro y hy
    have hle : w₀ 0 ≤ w₀ y := isMinOn_iff.mp hmin _ (by simp [hy])
    simpa [f, hy] using hle
  refine ⟨contact_slopes hb (hc.add hq.continuous.continuousOn) hf hbd, ?_⟩
  intro y hy
  have hn := isOpen_ball.mem_nhds hy.1
  have h := contact_estimates hy (hf.contDiffAt hn)
  exact ⟨h.1, contact_gradient hb ((hd.contDiffAt hn).differentiableAt (by simp)) hy, h.2.2⟩

end InnerProduct

end MAKH
