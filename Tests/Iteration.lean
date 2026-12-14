module

import MAKH

open Filter Set MeasureTheory Topology MAKH

-- MA §4.1, recurrence (rec) and its sum.
example {a μ : ℕ → ℝ} {C : ℝ} (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i, 0 ≤ μ i)
    (hC : 0 ≤ C) (hS : Summable μ)
    (hrec : ∀ i, a (i + 1) ≤ a i / 2 + C * μ i) :
    Summable a ∧ (∑' i, a i) ≤ 2 * a 0 + 2 * C * ∑' i, μ i :=
  iteration_sum ha hμ hC hS hrec

variable {E X : Type*} [NormedAddCommGroup E] [PseudoMetricSpace X]

-- MA §4.1, local Taylor error, convergence, and the tail bound.
example {a μ : ℕ → ℝ} {C D K s τ : ℝ} {P : ℕ → E} {B : X → E} {y : X}
    (ha : ∀ i, 0 ≤ a i) (hμ : ∀ i, 0 ≤ μ i) (hC : 0 ≤ C) (hS : Summable μ)
    (hrec : ∀ i, a (i + 1) ≤ a i / 2 + C * μ i)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (ht : 0 < τ) (ht1 : τ < 1)
    (hB : ContinuousAt B y) (hstep : ∀ i, ‖P (i + 1) - P i‖ ≤ D * a i)
    (hloc : ∀ i ε, 0 < ε → (∀ z ∈ Metric.ball y (s * τ ^ i), ‖B z - B y‖ ≤ ε) →
      ‖P i - B y‖ ≤ K * (a i + ε)) :
    Tendsto P atTop (𝓝 (B y)) ∧
      (∀ i, ‖B y - P i‖ ≤ D * ∑' n, a (i + n)) ∧
      ‖B y‖ ≤ ‖P 0‖ + D * (2 * a 0 + 2 * C * ∑' i, μ i) :=
  iteration_limit ha hμ hC hS hrec hD hK ht ht1 hB hstep hloc

-- MA §4.1, the Dini bound and absorption, uniformly over the centers.
example {ω : ℝ → ℝ} {R s τ C D K H M A : ℝ} {a : X → ℕ → ℝ}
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
      (ω R + (∫ t in Ioc 0 R, ω t / t) / |Real.log τ| + s / (1 - τ)))) :=
  iteration_uniform_bound hR hs ht ht1 hm hω hi hC hD hK hH hsmall ha ha₀ hP₀ hrec hB hstep hloc

example {s₀ τ D C : ℝ} (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ 2 * D * C * s / (1 - τ) ≤ 1 / 2 :=
  iteration_small_scale hs₀

example {H M k : ℝ} (hH : 0 ≤ H) (hk : k ≤ 1 / 2) (hb : H ≤ M + k * H) :
    H ≤ 2 * M :=
  iteration_absorb hH hk hb
