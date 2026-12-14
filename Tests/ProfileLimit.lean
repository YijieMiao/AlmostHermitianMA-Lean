module

import MAKH

open Set Filter Topology MeasureTheory MAKH.Profile
open scoped Real InnerProductSpace

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {z : α → ℝ} {h : α → E} {σ ρ B C K ε δ : ℝ}
  {G : E → E} {U : E → ℝ} {T : E →L[ℝ] E} {ℓ : E}

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1) (hm : (∫ x, h x ∂μ) = 0)
    (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hB : 0 ≤ B) (he : 0 ≤ ε) (hC : C ≤ (1+B) * K)
    (hsmall : √(cost μ z B h) ≤ σ * δ) (hi : Integrable (fun x => U (h x)) μ)
    (ht : ∀ v, ‖v‖ ≤ δ →
      U v ≤ ⟪ℓ, v⟫_ℝ + (K+ε) / 2 * ‖v‖ ^ 2 ∧ ‖G v - ℓ - T v‖ ≤ ε * ‖v‖)
    (hu : ∀ v w, ‖v‖ ≤ δ → ‖w‖ ≤ ρ →
      U w ≤ U v + ⟪G v, w-v⟫_ℝ + C / 2 * ‖w-v‖ ^ 2) :
    (∫ x, U (h x) ∂μ) ≤ (K+2*ε) / 2 * cost μ z B h :=
  small_scale_numerator hz hh hzb hm hb hσ hs hB he hC hsmall hi ht hu

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
example {V : ℕ → E → ℝ} {r : ℝ} {x : ℕ → α → E} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hclose : ∀ n v, ‖v‖ ≤ ρ → ‖V n v - U v‖ ≤ e n)
    (hb : ∀ n, ∀ᵐ i ∂μ, ‖x n i‖ ≤ ρ)
    (hvi : ∀ n, Integrable (fun i => V n (x n i)) μ)
    (hui : ∀ n, Integrable (fun i => U (x n i)) μ)
    (hlim : Tendsto (fun n => ∫ i, V n (x n i) ∂μ) atTop (𝓝 r)) :
    Tendsto (fun n => ∫ i, U (x n i) ∂μ) atTop (𝓝 r) :=
  moving_center_limit he hclose hb hvi hui hlim

example {F A P : ℕ → ℝ} {m : ℝ}
    (hp : ∀ n, 0 < P n) (ha : ∀ n, 0 < A n)
    (hs : Tendsto (fun n => A n / P n) atTop (𝓝 1))
    (hl : Tendsto (fun n => F n / A n) atTop (𝓝 m)) (hg : K / 2 < m)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ n, P n ≤ d →
      F n ≤ (K+2*ε) / 2 * P n) : ¬ Tendsto P atTop (𝓝 0) :=
  exclude_zero_scale hp ha hs hl hg hc

omit [CompleteSpace E] in
example {X : E} {I : ℝ → ℝ} {b M c : ℝ}
    (hz : MemLp z 2 μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hK : 0 < K) (hM : 0 ≤ M) (hc : 0 < c) (hd : 0 < δ)
    (ht : ∀ s : ℝ, |s| ≤ δ → b*s + (K/2 - M*|s|) * s^2 ≤ U (s • X))
    (hi : ∀ t : ℝ, 0 < t → t ≤ δ → Integrable (fun x => U ((t * z x) • X)) μ)
    (hI : ∀ t : ℝ, 0 < t → t ≤ δ → c * √t ≤ I t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), K/2 <
      (∫ x, U ((t * z x) • X) ∂μ) / (σ ^ 2 * t ^ 2 * Real.exp (-I t)) :=
  strict_linear_test hz hzm hzb hσ hs hK hM hc hd ht hi hI
