module

public import MAKH.JetOverlap

@[expose] public section

open Set Filter Topology Metric
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact first central difference of an affine-quadratic polynomial, at
any point of the chart. -/
theorem poly_centered_first (p : V) (c : ℝ) (L : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ x y, A x y = A y x)
    (x v : V) (r : ℝ) :
    Jet.poly p c L A (x + r • v) - Jet.poly p c L A (x - r • v) =
      2*r * (L v + A (x-p) v) := by
  simp only [Jet.poly,map_add,map_sub,map_smul,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul,hA v x,hA v p]
  ring

/-- Control the first and second coefficients of two polynomials on a common
ball from their value difference. The two expansion centres can differ. -/
theorem coefficients {p q x : V} {c b r a : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a)
    (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (h : ∀ y ∈ ball x (r/2), |Jet.poly p c L A y - Jet.poly q b M B y| ≤ a*r^2) :
    ‖(L + A (x-p)) - (M + B (x-q))‖ ≤ 4*a*r ∧ ‖A-B‖ ≤ 128*a := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have ht : ‖(r/4) • v‖ < r/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r/4),hv,mul_one]
      linarith only [hs]
    have hp := abs_le.mp (h (x + (r/4) • v) (by simpa [mem_ball,dist_eq_norm] using ht))
    have hm := abs_le.mp (h (x - (r/4) • v) (by simpa [mem_ball,dist_eq_norm] using ht))
    have h₁ := poly_centered_first p c L A hA x v (r/4)
    have h₂ := poly_centered_first q b M B hB x v (r/4)
    rw [Real.norm_eq_abs,_root_.sub_apply,_root_.add_apply,_root_.add_apply]
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(r/4) by positivity)).mp
    rw [← abs_of_pos (by positivity : 0 < 2*(r/4)),← abs_mul,abs_of_pos (by positivity : 0 < 2*(r/4))]
    apply abs_le.mpr
    constructor <;> linarith only [hp,hm,h₁,h₂]
  · rw [show 128*a = 2*(64*a) by ring]
    refine Jet.bilinear_bound (by positivity) ?_ (Jet.central_bound hs h)
    intro v w
    simp only [_root_.sub_apply,hA v w,hB v w]

/-- Successive scales improve geometrically. Both coefficients converge
without any regularity assumption on the function being approximated. -/
theorem coefficient_step {u : V → ℝ} {x : V} {c b r a τ ρ : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a) (ht : 0 < τ) (ht' : τ < 1) (hρ : ρ ≤ 1)
    (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (h : ∀ y ∈ ball x r, |u y - Jet.poly x c L A y| ≤ a*r^2)
    (h' : ∀ y ∈ ball x (r*τ), |u y - Jet.poly x b M B y| ≤ a*ρ*(r*τ)^2) :
    ‖L-M‖ ≤ (256/τ^2)*a*r ∧ ‖A-B‖ ≤ (256/τ^2)*a := by
  have hlt : r*τ ≤ r := mul_le_of_le_one_right hs.le ht'.le
  have hh (y) (hy : y ∈ ball x (r*τ/2)) :
      |Jet.poly x c L A y - Jet.poly x b M B y| ≤ (2*a/τ^2)*(r*τ)^2 := by
    have hy' := ball_subset_ball (half_le_self (mul_nonneg hs.le ht.le)) hy
    have h₁ := h y (ball_subset_ball hlt hy')
    have h₂ := h' y hy'
    rw [abs_sub_comm] at h₁
    have he := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ha hρ) (sq_nonneg (r*τ))
    have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlt 2) ha
    have hq : (2*a/τ^2)*(r*τ)^2 = 2*a*r^2 := by field_simp
    rw [hq]
    exact (abs_sub_le _ (u y) _).trans (by linarith only [h₁,h₂,he,he'])
  obtain ⟨h₁,h₂⟩ := coefficients (mul_pos hs ht) (by positivity) hA hB hh
  simp only [sub_self,map_zero,add_zero] at h₁
  constructor
  · refine h₁.trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht'.le ha,ha]
  · exact h₂.trans_eq (by ring)

theorem geometric_limit {Z : Type*} [NormedAddCommGroup Z] [CompleteSpace Z]
    {f : ℕ → Z} {r C : ℝ} (hr : r < 1)
    (h : ∀ n, ‖f n - f (n+1)‖ ≤ C * r^n) :
    ∃ z : Z, Tendsto f atTop (𝓝 z) ∧ ∀ i, ‖z - f i‖ ≤ C * r^i / (1-r) := by
  have hh (n) : dist (f n) (f (n+1)) ≤ C * r^n := by rw [dist_eq_norm]; exact h n
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr hh)
  refine ⟨z,hz,fun i => ?_⟩
  rw [← dist_eq_norm,dist_comm]
  exact dist_le_of_le_geometric_of_tendsto r C hr hh hz i

end MAKH.Frozen
