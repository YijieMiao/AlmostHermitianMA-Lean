module

public import MAKH.Dyadic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summing quadratic improvements and absorbing the Hessian (MA §4.1)

Here P i denotes the Hessian of the i-th polynomial. The field B represents the
actual Hessian in a chart. The input local comparison is the Taylor estimate
in terms of any upper bound on oscillation from the center. Only continuity at
that center is used to identify the limit. Neither a uniform modulus of B nor
convergence of the approximating Hessians is required.
-/

open Filter Set MeasureTheory Topology

namespace MAKH

/-- A finite telescoping calculation retains the nonnegative endpoint term. -/
theorem iteration_partial {a μ : ℕ → ℝ} {C : ℝ}
    (hrec : ∀ i, a (i + 1) ≤ a i / 2 + C * μ i) (n : ℕ) :
    (∑ i ∈ Finset.range n, a i) + 2 * a n ≤
      2 * a 0 + 2 * C * ∑ i ∈ Finset.range n, μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih, hrec n]

/-- Summability and a quantitative bound, derived simultaneously from (rec). -/
theorem iteration_sum {a μ : ℕ → ℝ} {C : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i, 0 ≤ μ i) (hC : 0 ≤ C) (hS : Summable μ)
    (hrec : ∀ i, a (i + 1) ≤ a i / 2 + C * μ i) :
    Summable a ∧ (∑' i, a i) ≤ 2 * a 0 + 2 * C * ∑' i, μ i := by
  have hb (n : ℕ) : (∑ i ∈ Finset.range n, a i) ≤ 2 * a 0 + 2 * C * ∑' i, μ i := by
    refine le_trans ?_ (add_le_add_right
      (mul_le_mul_of_nonneg_left (hS.sum_le_tsum (Finset.range n) (fun i _ ↦ hμ i))
        (mul_nonneg zero_le_two hC)) _)
    linarith only [iteration_partial hrec n, ha n]
  exact ⟨summable_of_sum_range_le ha hb, Real.tsum_le_of_sum_range_le ha hb⟩

variable {E X : Type*} [NormedAddCommGroup E] [PseudoMetricSpace X]

/-- A local Taylor error with the oscillation of the actual Hessian gives
convergence to its value at the center. No compactness of the chart is needed. -/
theorem iteration_tendsto {a : ℕ → ℝ} {K s τ : ℝ} {P : ℕ → E} {B : X → E} {y : X}
    (ha : Summable a) (hK : 0 ≤ K) (ht : 0 < τ) (ht1 : τ < 1) (hB : ContinuousAt B y)
    (hloc : ∀ i ε, 0 < ε → (∀ z ∈ Metric.ball y (s * τ ^ i), ‖B z - B y‖ ≤ ε) →
      ‖P i - B y‖ ≤ K * (a i + ε)) :
    Tendsto P atTop (𝓝 (B y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun t : ℝ ↦ K * (t + t)) 0 := by fun_prop
  have hδ : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * (t + t) < ε :=
    (hcont.eventually (gt_mem_nhds (by simpa using hε : K * (0 + 0) < ε))).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ₀, hδ'⟩ := (hpos.and hδ).exists
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousAt_iff.mp hB δ hδ₀
  have hlim : Tendsto (fun i : ℕ ↦ s * τ ^ i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).const_mul s
  filter_upwards [ha.tendsto_atTop_zero.eventually (gt_mem_nhds hδ₀),
    hlim.eventually (gt_mem_nhds hρ)] with i hi hrad
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hloc i δ hδ₀ ?_) (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (add_le_add_left hi.le δ) hK) hδ')
  intro z hz
  rw [← dist_eq_norm]
  exact (hρ' ((Metric.mem_ball.mp hz).trans hrad)).le

/-- The full tail estimate and bound at the center, for a general normed group. -/
theorem iteration_limit {a μ : ℕ → ℝ} {C D K s τ : ℝ} {P : ℕ → E} {B : X → E} {y : X}
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i, 0 ≤ μ i) (hC : 0 ≤ C) (hS : Summable μ)
    (hrec : ∀ i, a (i + 1) ≤ a i / 2 + C * μ i)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (ht : 0 < τ) (ht1 : τ < 1)
    (hB : ContinuousAt B y) (hstep : ∀ i, ‖P (i + 1) - P i‖ ≤ D * a i)
    (hloc : ∀ i ε, 0 < ε → (∀ z ∈ Metric.ball y (s * τ ^ i), ‖B z - B y‖ ≤ ε) →
      ‖P i - B y‖ ≤ K * (a i + ε)) :
    Tendsto P atTop (𝓝 (B y)) ∧
      (∀ i, ‖B y - P i‖ ≤ D * ∑' n, a (i + n)) ∧
      ‖B y‖ ≤ ‖P 0‖ + D * (2 * a 0 + 2 * C * ∑' i, μ i) := by
  obtain ⟨hs, hb⟩ := iteration_sum ha hμ hC hS hrec
  have hL := iteration_tendsto hs hK ht ht1 hB hloc
  have hd (i : ℕ) : dist (P i) (P i.succ) ≤ D * a i := by
    rw [dist_comm, dist_eq_norm]
    exact hstep i
  have htail (i : ℕ) : ‖B y - P i‖ ≤ D * ∑' n, a (i + n) := by
    rw [← dist_eq_norm, dist_comm, ← tsum_mul_left]
    exact dist_le_tsum_of_dist_le_of_tendsto _ hd (hs.mul_left D) hL i
  refine ⟨hL, htail, ?_⟩
  have hf := htail 0
  simp only [zero_add] at hf
  linarith only [norm_sub_norm_le (B y) (P 0), hf, mul_le_mul_of_nonneg_left hb hD]

/-- The small coefficient need not have a sign. -/
theorem iteration_absorb {H M k : ℝ} (hH : 0 ≤ H) (hk : k ≤ 1 / 2)
    (hb : H ≤ M + k * H) : H ≤ 2 * M := by
  linarith only [hb, mul_le_mul_of_nonneg_right hk hH]

/-- The initial radius can be fixed before any estimate of the unknown H. -/
theorem iteration_small_scale {s₀ τ D C : ℝ} (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ 2 * D * C * s / (1 - τ) ≤ 1 / 2 := by
  have hc : ContinuousAt (fun s : ℝ ↦ 2 * D * C * s / (1 - τ)) 0 := by
    exact (continuousAt_const.mul continuousAt_id).div_const _
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * D * C * s / (1 - τ) < 1 / 2 :=
    (hc.eventually (gt_mem_nhds (by norm_num :
      2 * D * C * 0 / (1 - τ) < 1 / 2))).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 s₀ := Ioo_mem_nhdsGT hs₀
  obtain ⟨s, hs, hs'⟩ := (hh.and hsmall).exists
  exact ⟨s, hs.1, hs.2.le, hs'.le⟩

/-- Uniform estimate across all centers. R is the scaled initial radius at
which the modulus is evaluated. The coefficient of the unknown supremum H
is obtained by summing the geometric error, then absorbed. -/
theorem iteration_uniform_bound {ω : ℝ → ℝ} {R s τ C D K H M A : ℝ} {a : X → ℕ → ℝ}
    {P : X → ℕ → E} {B : X → E} [Nonempty X]
    (hR : 0 < R) (hs : 0 < s) (ht : 0 < τ) (ht1 : τ < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (hω : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    (hi : IntegrableOn (fun t ↦ ω t / t) (Ioc 0 R))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hH : IsLUB (range (fun y ↦ ‖B y‖)) H)
    (hsmall : 2 * D * C * s / (1 - τ) ≤ 1 / 2)
    (ha : ∀ y i, 0 ≤ a y i) (ha₀ : ∀ y, a y 0 ≤ A) (hP₀ : ∀ y, ‖P y 0‖ ≤ M)
    (hrec : ∀ y i, a y (i + 1) ≤ a y i / 2 +
      C * (ω (R * τ ^ i) + (1 + H) * s * τ ^ i))
    (hB : Continuous B) (hstep : ∀ y i, ‖P y (i + 1) - P y i‖ ≤ D * a y i)
    (hloc : ∀ y i ε, 0 < ε → (∀ z ∈ Metric.ball y (s * τ ^ i), ‖B z - B y‖ ≤ ε) →
      ‖P y i - B y‖ ≤ K * (a y i + ε)) :
    H ≤ 2 * (M + D * (2 * A + 2 * C *
      (ω R + (∫ t in Ioc 0 R, ω t / t) / |Real.log τ| + s / (1 - τ)))) := by
  obtain ⟨y₀⟩ := ‹Nonempty X›
  have hH₀ : 0 ≤ H := (norm_nonneg (B y₀)).trans (hH.1 (mem_range_self y₀))
  let μ := fun i : ℕ ↦ ω (R * τ ^ i) + (1 + H) * s * τ ^ i
  have hμ (i : ℕ) : 0 ≤ μ i := by
    have hΩ := hω (R * τ ^ i) ⟨mul_pos hR (pow_pos ht _),
      mul_le_of_le_one_right hR.le (pow_le_one₀ ht.le ht1.le)⟩
    exact add_nonneg hΩ (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hH₀) hs.le)
      (pow_nonneg ht.le _))
  obtain ⟨hΩs, hΩb⟩ := dini_geometric_sum hR ht ht1 hm hω hi
  have hgeo := (summable_geometric_of_lt_one ht.le ht1).mul_left ((1 + H) * s)
  have hS : Summable μ := hΩs.add hgeo
  have hμb : (∑' i, μ i) ≤ ω R + (∫ t in Ioc 0 R, ω t / t) / |Real.log τ| +
      (1 + H) * s / (1 - τ) := by
    unfold μ
    rw [hΩs.tsum_add hgeo, tsum_mul_left, tsum_geometric_of_lt_one ht.le ht1, div_eq_mul_inv
      ((1 + H) * s)]
    exact add_le_add_left hΩb _
  apply iteration_absorb hH₀ hsmall
  apply hH.2
  rintro _ ⟨y, rfl⟩
  have hb := (iteration_limit (ha y) hμ hC hS (hrec y) hD hK ht ht1
    (hB.continuousAt (x := y)) (hstep y) (hloc y)).2.2
  refine hb.trans ?_
  refine (add_le_add (hP₀ y) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ha₀ y) zero_le_two)
      (mul_le_mul_of_nonneg_left hμb (mul_nonneg zero_le_two hC))) hD)).trans ?_
  exact le_of_eq (by ring)

end MAKH
