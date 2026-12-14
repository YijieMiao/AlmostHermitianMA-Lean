module

public import MAKH.PerronIteration

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

variable [FiniteDimensional ℝ V]


/-- A uniform quadratic approximation on a closed subball can be corrected
to a polynomial solving the equation exactly. No ellipticity is needed here. -/
theorem correct_poly (e : d → V) (hG : Continuous G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hτ : 0 < τ) (htau : τ < 1) {η : ℝ} (hη : 0 < η)
    {c : ℝ} {M : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hsym : ∀ v w, A v w = A w v)
    (hb : ∀ y ∈ closedBall (0:V) τ, |u y - Jet.poly 0 c M A y| ≤ η * τ^2) :
    ∃ H : V →L[ℝ] V →L[ℝ] ℝ, (∀ v w, H v w = H w v) ∧ G (coeff e H) = 0 ∧
      ∀ y ∈ closedBall (0:V) τ, |u y - Jet.poly 0 c M H y| ≤ 4 * η * τ^2 := by
  let J : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let H : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t ↦ A+(2*t) • J
  have hH (t : ℝ) (v w : V) : H t v w = H t w v := by
    change A v w + 2*t*⟪v,w⟫ = A w v + 2*t*⟪w,v⟫
    rw [hsym v w, real_inner_comm]
  let P := fun t ↦ Jet.poly 0 c M (H t)
  have hP (t : ℝ) : ContDiff ℝ 2 (P t) := by unfold P Jet.poly; fun_prop
  have hp (t : ℝ) (y : V) : P t y = Jet.poly 0 c M A y + t * ‖y‖^2 := by
    simp only [P, Jet.poly, sub_zero]
    change _ + (A y y + 2*t*⟪y,y⟫)/2 = _
    rw [real_inner_self_eq_norm_sq]
    ring
  have hin : closedBall (0:V) τ ⊆ ball (0:V) 1 := closedBall_subset_ball htau
  have hsphere := isCompact_closedBall (0:V) τ
  have hz := mem_closedBall_self (x := (0:V)) hτ.le
  have h0 := abs_le.mp (hb 0 hz)
  have hpos : 0 < η * τ^2 := by positivity
  let f := fun t ↦ G (coeff e (H t))
  have hpos' : 0 ≤ f (3*η) := by
    obtain ⟨z,hz',hm⟩ := hsphere.exists_isMaxOn ⟨0,hz⟩
      ((hc.mono hin).sub (hP (3*η)).continuous.continuousOn)
    rcases (mem_closedBall.mp hz').lt_or_eq with hi|hi
    · have hv := hs z (hin hz') _ (hP (3*η)).contDiffAt
        (hm.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball.mpr hi)))
      rw [show P (3*η) = Jet.poly 0 c M (H (3*η)) from rfl, poly_matrix e _ _ _ _ (hH _)] at hv
      exact hv
    · have hmax : u 0 - P (3*η) 0 ≤ u z - P (3*η) z := hm hz
      rw [dist_zero_right] at hi
      rw [hp, hp, norm_zero, hi] at hmax
      linarith only [hmax,h0.1,(abs_le.mp (hb z hz')).2,hpos]
  have hneg' : f (-(3*η)) ≤ 0 := by
    obtain ⟨z,hz',hm⟩ := hsphere.exists_isMinOn ⟨0,hz⟩
      ((hc.mono hin).sub (hP (-(3*η))).continuous.continuousOn)
    rcases (mem_closedBall.mp hz').lt_or_eq with hi|hi
    · have hv := ht z (hin hz') _ (hP (-(3*η))).contDiffAt
        (hm.isLocalMin (closedBall_mem_nhds_of_mem (mem_ball.mpr hi)))
      rw [show P (-(3*η)) = Jet.poly 0 c M (H (-(3*η))) from rfl,
        poly_matrix e _ _ _ _ (hH _)] at hv
      exact hv
    · have hmin : u z - P (-(3*η)) z ≤ u 0 - P (-(3*η)) 0 := hm hz
      rw [dist_zero_right] at hi
      rw [hp, hp, norm_zero, hi] at hmin
      linarith only [hmin,h0.2,(abs_le.mp (hb z hz')).1,hpos]
  have hf : Continuous f := by
    apply hG.comp (f := fun t ↦ coeff e (H t))
    apply continuous_matrix
    intro i j
    change Continuous (fun t : ℝ ↦ A (e i) (e j) + 2*t*⟪e i,e j⟫)
    fun_prop
  obtain ⟨t,hmem,he⟩ := intermediate_value_Icc (neg_le_self (by positivity : 0 ≤ 3*η))
    hf.continuousOn (show (0:ℝ) ∈ Icc (f (-(3*η))) (f (3*η)) from ⟨hneg',hpos'⟩)
  refine ⟨H t,hH t,he,?_⟩
  intro y hy
  change |u y - P t y| ≤ _
  rw [hp, ← sub_sub]
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hy) 2
  calc
    _ ≤ |u y - Jet.poly 0 c M A y| + |t * ‖y‖^2| := abs_sub _ _
    _ ≤ η * τ^2 + 3 * η * τ^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
      exact add_le_add (hb y hy)
        (mul_le_mul (abs_le.mpr hmem) hsquare (sq_nonneg _) (by positivity))
    _ = _ := by ring

end MAKH.Perron
