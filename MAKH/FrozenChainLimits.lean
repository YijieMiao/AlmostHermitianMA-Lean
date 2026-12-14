module

public import MAKH.FrozenChainDiff

@[expose] public section

open Set Filter Topology Metric
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Replace the approximate coefficients by their limits in a uniform
second-order expansion, retaining the correct radius squared. -/
theorem move_coefficients {u : V → ℝ} {x : V} {r a D c : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a) (hd : 0 ≤ D)
    (h : ∀ y ∈ ball x r, |u y - Jet.poly x c M B y| ≤ a*r^2)
    (hl : ‖L-M‖ ≤ D*a*r) (hb : ‖A-B‖ ≤ D*a)
    (y : V) (hy : y ∈ ball x r) :
    |u y - Jet.poly x (u x) L A y| ≤ (2 + 2*D)*a*r^2 := by
  have hz : ‖y-x‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
  have h₀ := h x (mem_ball_self hs)
  simp [Jet.poly] at h₀
  have h₁ := ((L-M).le_opNorm (y-x)).trans
    (mul_le_mul hl hz (norm_nonneg _) (by positivity))
  have h₂ := (((A-B) (y-x)).le_opNorm (y-x)).trans
    (mul_le_mul (((A-B).le_opNorm (y-x)).trans
      (mul_le_mul hb hz (norm_nonneg _) (by positivity))) hz (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs,_root_.sub_apply] at h₁
  rw [Real.norm_eq_abs,_root_.sub_apply,_root_.sub_apply] at h₂
  have h₃ := h y hy
  unfold Jet.poly at h₃ ⊢
  rw [abs_le] at h₀ h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₀,h₁,h₂,h₃,show 0 ≤ D*a*r^2 by positivity]

/-- A geometric sequence of second-order approximations at one point gives
a symmetric limiting quadratic coefficient. The solution may be any function.
All constants below are independent of the centre. -/
theorem point_jet {u : V → ℝ} {x : V} {s a τ ρ : ℝ}
    (hs : 0 < s) (ha : 0 < a) (ht : 0 < τ) (ht' : τ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : ∀ y ∈ ball x s, |u y| ≤ a*s^2)
    (h : ∀ j : ℕ, ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c L A y| ≤ a * ρ^j * (s*τ^j)^2) :
    let D := (256/τ^2)/(1-ρ)
    ∃ (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ‖A‖ ≤ (256+D)*a ∧
      ∀ i : ℕ, ∀ y ∈ ball x (s*τ^i),
        |u y - Jet.poly x (u x) L A y| ≤ (2+2*D)*a * ρ^i * (s*τ^i)^2 := by
  intro D
  have hd : 0 ≤ D := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
  choose c L A hA herr using h
  have hstep (i : ℕ) :
      ‖L i - L (i+1)‖ ≤ (256/τ^2)*a*s*(ρ*τ)^i ∧
      ‖A i - A (i+1)‖ ≤ (256/τ^2)*a*ρ^i := by
    have he := herr (i+1)
    rw [pow_succ τ,pow_succ ρ,← mul_assoc s,← mul_assoc a] at he
    obtain ⟨h₁,h₂⟩ := coefficient_step (show 0 < s*τ^i by positivity)
      (by positivity : 0 ≤ a*ρ^i) ht ht' hr'.le (hA i) (hA (i+1)) (herr i) he
    exact ⟨h₁.trans_eq (by rw [mul_pow]; ring),h₂.trans_eq (by ring)⟩
  have hrt := (mul_le_of_le_one_right hr.le ht'.le).trans_lt hr'
  obtain ⟨M,_,hM⟩ := geometric_limit hrt (fun i => (hstep i).1)
  obtain ⟨B,hlim,hB⟩ := geometric_limit (f := A) hr' (fun i => (hstep i).2)
  have hbound (i) : ‖B - A i‖ ≤ D*(a*ρ^i) := (hB i).trans_eq (by unfold D; ring)
  refine ⟨M,B,?_,?_,?_⟩
  · intro v w
    have htend (z t : V) : Tendsto (fun i => A i z t) atTop (𝓝 (B z t)) := by
      have hcont : Continuous (fun T : V →L[ℝ] V →L[ℝ] ℝ => T z t) := by fun_prop
      exact (hcont.tendsto B).comp hlim
    exact tendsto_nhds_unique (htend v w) ((htend w v).congr (fun i => hA i w v))
  · have h₀ := herr 0
    simp only [pow_zero,mul_one] at h₀
    have hpoly (y) (hy : y ∈ ball x (s/2)) :
        |Jet.poly x (c 0) (L 0) (A 0) y - Jet.poly x 0 0 0 y| ≤ (2*a)*s^2 := by
      have hy' := ball_subset_ball (half_le_self hs.le) hy
      have hsmall := h₀ y hy'
      have hz : Jet.poly x 0 0 0 y = 0 := by simp [Jet.poly]
      rw [hz,sub_zero]
      rw [abs_le] at hsmall ⊢
      constructor <;> linarith only [hsmall,abs_le.mp (hu y hy')]
    have hc := (coefficients hs (by positivity) (hA 0) (by simp) hpoly).2
    rw [show A 0 - 0 = A 0 by ext; simp] at hc
    have he := hbound 0
    rw [pow_zero,mul_one] at he
    linarith only [hc,he,norm_sub_norm_le B (A 0)]
  · intro i y hy
    have hl : ‖M-L i‖ ≤ D*(a*ρ^i)*(s*τ^i) := by
      refine (hM i).trans ((div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr hr') (sub_le_sub_left (mul_le_of_le_one_right hr.le ht'.le) 1)).trans_eq ?_)
      unfold D
      rw [mul_pow]
      ring
    rw [mul_assoc (2+2*D) a]
    exact move_coefficients (by positivity) (by positivity) hd (herr i) hl (hbound i) y hy

end MAKH.Frozen
