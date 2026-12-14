module

public import MAKH.MaxBaseTaylor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff
namespace MAKH.Profile

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : X → E → ℝ} {A : ℝ → ℝ} {C K B ρ : ℝ}

theorem orbit_total_upper (hρ : 0 < ρ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ x, ContDiff ℝ ∞ (U x)) (h0 : ∀ x, U x 0 = 0)
    (hc : ∀ x v, ‖v‖ ≤ ρ → ‖Jet.d2 (U x) v‖ ≤ C)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → (t-s)/2 ≤ A t - A s)
    (ha₀ : A 0 = 0) (x : X) (u : Lp E 2 intervalLaw) (hu : u ∈ feasible intervalLaw ρ) :
    (∫ t, U x (u t) ∂intervalLaw) ≤ 2*C * A (cost intervalLaw id B u) := by
  have hm := Lp.memLp u
  have hp := profile_cost_range hB hm hu.2
  have hd := ha 0 _ le_rfl hp.1 hp.2
  rw [ha₀,sub_zero,sub_zero] at hd
  have hi := profile_integrable (h x).continuous hm.aestronglyMeasurable hu.2
  have hh := hm.integrable (by norm_num)
  have h₁ := hh.const_inner (𝕜 := ℝ) (orbitGrad (U x) 0)
  have h₂ := hm.norm.integrable_sq.const_mul (2*C/2)
  have ht : (∫ t, U x (u t) ∂intervalLaw) ≤
      ∫ t, ⟪orbitGrad (U x) 0,u t⟫_ℝ + 2*C/2 * ‖u t‖ ^ 2 ∂intervalLaw := by
    apply integral_mono_ae hi (h₁.add h₂)
    filter_upwards [hu.2] with t ht
    simpa only [h0,sub_zero,zero_add] using!
      orbit_upper (h x) hC (hc x) 0 _ (by simpa using hρ.le) ht
  rw [integral_add h₁ h₂,integral_inner hh,hu.1,inner_zero_right,zero_add,integral_const_mul] at ht
  have hc' : (∫ t, ‖u t‖ ^ 2 ∂intervalLaw) ≤ cost intervalLaw id B u :=
    le_add_of_nonneg_right (mul_nonneg hB (integral_nonneg fun _ => sq_nonneg _))
  linarith only [ht,mul_le_mul_of_nonneg_left hc' hC, mul_le_mul_of_nonneg_left hd hC]

variable [MetricSpace X] [CompactSpace X]

set_option maxHeartbeats 800000 in
theorem orbit_near_zero (hρ : 0 < ρ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hgap : 2*C ≤ (1+B)*K)
    (h : ∀ x, ContDiff ℝ ∞ (U x)) (h0 : ∀ x, U x 0 = 0)
    (hj : ContinuousOn (fun z : X × E => Jet.d2 (U z.1) z.2) (univ ×ˢ closedBall 0 ρ))
    (hc : ∀ x v, ‖v‖ ≤ ρ → ‖Jet.d2 (U x) v‖ ≤ C)
    (hK : ∀ x v, Jet.d2 (U x) 0 v v ≤ K * ‖v‖ ^ 2)
    (ε : ℝ) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x (u : Lp E 2 intervalLaw),
      u ∈ feasible intervalLaw ρ → cost intervalLaw id B u ≤ d →
        (∫ t, U x (u t) ∂intervalLaw) ≤ (K+2*ε)/2 * cost intervalLaw id B u := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨a,ha,ha'⟩ := (Metric.uniformContinuousOn_iff (α:=X × E) (β:=E →L[ℝ] E →L[ℝ] ℝ)).mp
    ((isCompact_univ.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hj)
      (ε/8) (by positivity)
  let δ := min (a/4) (ρ/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ a/4 := min_le_left _ _
  have hδ₂ : δ ≤ ρ/2 := min_le_right _ _
  have hs : (∫ t, (id t)^2 ∂intervalLaw) = √(1/3)^2 :=
    intervalLaw_second.trans (Real.sq_sqrt (by norm_num)).symm
  refine ⟨(√(1/3)*δ)^2,by positivity,?_⟩
  intro x u hu hp
  let T := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Jet.d2 (U x) 0)
  have hh (w : E) (hw : ‖w‖ ≤ 2*δ) :
      ‖Jet.d2 (U x) w - Jet.d2 (U x) 0‖ ≤ ε/8 := by
    rw [← dist_eq_norm (Jet.d2 (U x) w) (Jet.d2 (U x) 0)]
    exact (ha' (x:=(x,w)) ⟨mem_univ _,mem_closedBall_zero_iff.mpr (by linarith)⟩
      (y:=(x,(0:E))) ⟨mem_univ _,mem_closedBall_self hρ.le⟩
      (by simp [Prod.dist_eq]; linarith)).le
  have hm := Lp.memLp u
  refine small_scale_numerator (ℓ:=orbitGrad (U x) 0) (T:=T) (G:=orbitGrad (U x))
    (z:=id) intervalLaw_memLp hm intervalLaw_bound hu.1 hu.2 (by positivity) hs
    hB he.le hgap (Real.sqrt_le_iff.mpr ⟨by positivity,hp⟩)
      (profile_integrable (h x).continuous hm.aestronglyMeasurable hu.2) ?_ ?_
  · intro v hv
    refine ⟨?_,?_⟩
    · have ht := orbit_taylor (h x) (h0 x) (show 0 ≤ ε/8 by positivity)
        (v:=v) (fun w hw => hh w (by linarith))
      rw [orbitGrad_inner]
      linarith only [(abs_le.mp ht).2,hK x v]
    · exact (orbit_grad_remainder (h x) (v:=v)
        (fun w hw => hh w (by linarith))).trans (mul_le_mul_of_nonneg_right
          (by linarith) (norm_nonneg _))
  · intro v w hv hw
    exact orbit_upper (h x) hC (hc x) v w (by linarith) hw

end MAKH.Profile
