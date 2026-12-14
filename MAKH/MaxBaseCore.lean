module

public import MAKH.ProfileLinear
public import MAKH.ProfileInterval
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! Compact moving centers for the quotient in MA §3.1. The variable
x may also include a choice of orthonormal frame. U is centered and
divided by the weight, so the cost correction no longer depends on x. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace

namespace MAKH.Profile
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ρ B : ℝ}

omit [FiniteDimensional ℝ E] in
theorem profile_cost_congr {u v : ℝ → E} (hu : u =ᵐ[intervalLaw] v) (B : ℝ) :
    cost intervalLaw id B u = cost intervalLaw id B v := by
  have hc : coeff intervalLaw id u = coeff intervalLaw id v := by
    unfold coeff
    congr 1
    exact integral_congr_ae (hu.mono fun _ h ↦ by simp only [h])
  unfold cost
  rw [hc]
  congr 1
  · exact integral_congr_ae (hu.mono fun _ h ↦ by simp only [h])
  congr 1
  exact integral_congr_ae (hu.mono fun _ h ↦ by simp only [h])

theorem profile_cost_range (hB : 0 ≤ B) {u : ℝ → E} (hu : MemLp u 2 intervalLaw)
    (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) :
    cost intervalLaw id B u ∈ Icc 0 ((1+B)*ρ^2) := by
  have hz : MemLp (id : ℝ → ℝ) 2 intervalLaw := intervalLaw_memLp
  have hs : (∫ x, (id x)^2 ∂intervalLaw) = √(1/3)^2 :=
    intervalLaw_second.trans (Real.sq_sqrt (by norm_num)).symm
  have h := cost_bounds hz hu (by positivity) hs hB
  have he : (∫ x, ‖u x‖ ^ 2 ∂intervalLaw) ≤ ρ^2 := by
    have h := integral_mono_ae hu.norm.integrable_sq (integrable_const (ρ^2))
      (hb.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
    simpa using h
  exact ⟨(integral_nonneg fun x => sq_nonneg _).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

theorem profile_integrable {U : E → ℝ} (hU : Continuous U) {u : ℝ → E}
    (hu : AEStronglyMeasurable u intervalLaw) (hb : ∀ᵐ x ∂intervalLaw, ‖u x‖ ≤ ρ) :
    Integrable (fun x => U (u x)) intervalLaw := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) ρ).exists_bound_of_continuousOn hU.continuousOn
  apply (integrable_const C).mono' (hU.comp_aestronglyMeasurable hu)
  exact hb.mono fun t ht => hC _ (mem_closedBall_zero_iff.mpr ht)

/-- All trial values, using actual equivalence classes of profiles. -/
def trialValues (U : X → E → ℝ) (A : ℝ → ℝ) (B ρ : ℝ) : Set ℝ :=
  {q | ∃ (x : X) (u : Lp E 2 intervalLaw), u ∈ feasible intervalLaw ρ ∧
    0 < cost intervalLaw id B u ∧
    (∫ t, U x (u t) ∂intervalLaw) / A (cost intervalLaw id B u) = q}

omit [FiniteDimensional ℝ E] in
theorem trial_of_profile {U : X → E → ℝ} (A : ℝ → ℝ) {x : X} {u : ℝ → E}
    (hu : AEStronglyMeasurable u intervalLaw) (hm : (∫ t, u t ∂intervalLaw) = 0)
    (hb : ∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) (hp : 0 < cost intervalLaw id B u) :
    (∫ t, U x (u t) ∂intervalLaw) / A (cost intervalLaw id B u) ∈ trialValues U A B ρ := by
  have h : MemLp u 2 intervalLaw := MemLp.of_bound hu ρ hb
  have he := h.coeFn_toLp
  refine ⟨x,h.toLp u,⟨(integral_congr_ae he).trans hm, ?_⟩,?_,?_⟩
  · filter_upwards [he,hb] with t h₁ h₂
    exact h₁.symm ▸ h₂
  · rwa [profile_cost_congr he]
  · rw [profile_cost_congr he]
    exact congrArg (· / A (cost intervalLaw id B u))
      (integral_congr_ae (he.mono fun t ht => congrArg (U x) ht))

variable [MetricSpace X] [CompactSpace X]

/-- Continuity in the center is uniform over every feasible moving profile.
No derivative with respect to the center is used. -/
theorem freeze_profile_center {U : X → E → ℝ} (hU : ∀ x, Continuous (U x))
    (hj : ContinuousOn (fun z : X × E => U z.1 z.2) (univ ×ˢ closedBall 0 ρ))
    {x : ℕ → X} {y : X} (hx : Tendsto x atTop (𝓝 y))
    {u : ℕ → Lp E 2 intervalLaw} (hu : ∀ n, u n ∈ feasible intervalLaw ρ) {r : ℝ}
    (hl : Tendsto (fun n => ∫ t, U (x n) (u n t) ∂intervalLaw) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ t, U y (u n t) ∂intervalLaw) atTop (𝓝 r) := by
  let _ := FiniteDimensional.proper ℝ E
  have h : Tendsto (fun n => (∫ t, U (x n) (u n t) ∂intervalLaw) -
      ∫ t, U y (u n t) ∂intervalLaw) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_univ.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hj)
      (ε/2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hx δ hδ] with n hn
    have hi (z : X) := profile_integrable (hU z) (Lp.memLp (u n)).aestronglyMeasurable (hu n).2
    rw [dist_zero_right, ← integral_sub (hi (x n)) (hi y)]
    have hbound : ∀ᵐ t ∂intervalLaw, ‖U (x n) (u n t) - U y (u n t)‖ ≤ ε/2 := by
      filter_upwards [(hu n).2] with t ht
      have ht' : u n t ∈ closedBall (0:E) ρ := mem_closedBall_zero_iff.mpr ht
      rw [← dist_eq_norm]
      exact (hd (x := (x n,u n t)) ⟨mem_univ _,ht'⟩ (y := (y,u n t)) ⟨mem_univ _,ht'⟩
        (by simpa [Prod.dist_eq, max_lt_iff] using hn)).le
    have hd' := norm_integral_le_of_norm_le_const (μ := intervalLaw)
      (f := fun t => U (x n) (u n t) - U y (u n t)) hbound
    exact lt_of_le_of_lt (by simpa using hd') (half_lt_self hε)
  simpa only [sub_sub_cancel,sub_zero] using hl.sub h

end MAKH.Profile
