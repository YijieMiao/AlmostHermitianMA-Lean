module

public import MAKH.FrozenChainLimits

@[expose] public section

open Set Filter Topology Metric
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A radius in the geometric sequence is comparable to the separation.
Starting the search at n makes the index tend to infinity with the precision. -/
theorem adjacent_radius {s τ r : ℝ} (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1)
    (hr : 0 < r) (n : ℕ) (hn : r ≤ s*τ^n/2) :
    ∃ i : ℕ, n ≤ i ∧ r ≤ s*τ^i/2 ∧ τ/2 * (s*τ^i) < r := by
  have hz : Tendsto (fun i : ℕ => s*τ^i/2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul s).div_const 2
  have he : ∃ i : ℕ, s*τ^i/2 < r := (hz.eventually (gt_mem_nhds hr)).exists
  have hk := Nat.find_spec he
  have hni : n < Nat.find he := by
    by_contra! hle
    have hpow := pow_le_pow_of_le_one ht.le ht'.le hle
    exact hk.not_ge (hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hs.le) zero_le_two))
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hni))
  refine ⟨i,by omega,not_lt.mp (Nat.find_min he (by omega)),?_⟩
  rw [hi,pow_succ] at hk
  linarith only [hk]

/-- A vanishing normalized error on geometric balls gives the full Fréchet
derivative, including all intermediate radii. -/
theorem derivative_from_scales {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : V → Z} {L : V →L[ℝ] Z} {W : Set V} {x : V} {s τ : ℝ} {b : ℕ → ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1)
    (hx : W ∈ 𝓝 x) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ i : ℕ, ∀ y ∈ W, dist y x ≤ s*τ^i/2 →
      ‖f y - f x - L (y-x)‖ ≤ b i * (s*τ^i)) : HasFDerivAt f L x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro c hc
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hb.eventually (ge_mem_nhds
    (show 0 < c*(τ/2) by positivity)))
  filter_upwards [hx,ball_mem_nhds x (show 0 < s*τ^n/2 by positivity)] with y hy hry
  change ‖f y - f x - L (y-x)‖ ≤ c * ‖y-x‖
  by_cases he : y = x
  · simp [he]
  obtain ⟨i,hni,hi,hlo⟩ := adjacent_radius hs ht ht' (dist_pos.mpr he) n (mem_ball.mp hry).le
  rw [← dist_eq_norm y x]
  refine (h i y hy hi).trans ((mul_le_mul_of_nonneg_right (hn i hni) (by positivity :
    0 ≤ s*τ^i)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hlo.le hc.le

/-- The first limiting coefficient is the actual derivative. -/
theorem first_from_expansion {u : V → ℝ} {x : V} {L : V →L[ℝ] ℝ}
    {A : V →L[ℝ] V →L[ℝ] ℝ} {s τ ρ C : ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1) (hr : 0 < ρ) (hr' : ρ < 1)
    (hc : 0 ≤ C)
    (h : ∀ i : ℕ, ∀ y ∈ ball x (s*τ^i),
      |u y - Jet.poly x (u x) L A y| ≤ C * ρ^i * (s*τ^i)^2) : HasFDerivAt u L x := by
  have hz : Tendsto (fun i : ℕ => (C + ‖A‖/2) * (s*τ^i)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul s).const_mul
      (C + ‖A‖/2)
  refine derivative_from_scales hs ht ht' univ_mem hz ?_
  intro i y _ hy
  let r := s*τ^i
  have hp : 0 < r := by unfold r; positivity
  have hd : ‖y-x‖ ≤ r := by rw [← dist_eq_norm]; exact hy.trans (half_le_self hp.le)
  have he := h i y (mem_ball.mpr (hy.trans_lt (half_lt_self hp)))
  have hb := ((A (y-x)).le_opNorm (y-x)).trans
    (mul_le_mul ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg A)))
      hd (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs] at hb ⊢
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hc (pow_le_one₀ hr.le hr'.le)) (sq_nonneg _))
  unfold Jet.poly at he'
  unfold r at hb
  rw [abs_le] at hb he' ⊢
  constructor <;> linarith only [hb,he']

/-- Two nearby expansions give first- and second-coefficient control. The
linear estimate is the remainder required for differentiability of Du. -/
theorem compare_expansions {u : V → ℝ} {x y : V} {L M : V →L[ℝ] ℝ}
    {A B : V →L[ℝ] V →L[ℝ] ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hd : dist y x ≤ s/2) (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (hx : ∀ z ∈ ball x s, |u z - Jet.poly x (u x) L A z| ≤ a*s^2)
    (hy : ∀ z ∈ ball y s, |u z - Jet.poly y (u y) M B z| ≤ a*s^2) :
    ‖M-L-A (y-x)‖ ≤ 8*a*s ∧ ‖B-A‖ ≤ 256*a := by
  have he (z) (hz : z ∈ ball y (s/2)) :
      |Jet.poly y (u y) M B z - Jet.poly x (u x) L A z| ≤ (2*a)*s^2 := by
    have hzy := mem_ball.mp hz
    have h₁ := hy z (mem_ball.mpr (by linarith only [hzy,hs]))
    have h₂ := hx z (mem_ball.mpr (by linarith only [hzy,hd,dist_triangle z y x]))
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨h₁,h₂⟩ := coefficients hs (by positivity) hB hA he
  simp only [sub_self,map_zero,add_zero,sub_add_eq_sub_sub] at h₁
  exact ⟨h₁.trans_eq (by ring),h₂.trans_eq (by ring)⟩

end MAKH.Frozen
