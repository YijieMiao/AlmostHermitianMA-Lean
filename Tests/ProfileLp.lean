module

import MAKH

open Set Filter Topology MeasureTheory MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {z : α → ℝ} {σ ρ B C P κ : ℝ}

example (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    ∃ T : Lp E 2 μ →L[ℝ] E, (∀ u, T u = σ • coeff μ z u) ∧
      (∀ u, ‖T u‖ ≤ ‖u‖) ∧ ∀ B u, energy T B u = cost μ z B u :=
  l2_projection hz hσ hs

example : feasible (E := E) μ ρ =
    {u : Lp E 2 μ | (∫ x, u x ∂μ) = 0 ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ ρ} := rfl

variable [IsProbabilityMeasure μ]

example : IsClosed (feasible (E := E) μ ρ) := feasible_closed

example : Convex ℝ (feasible (E := E) μ ρ) := feasible_convex

-- MA §3.1, the positive-scale step at the limiting center.
example [FiniteDimensional ℝ E] {U : E → ℝ} {A : ℝ → ℝ} {M : ℝ}
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hU : Continuous U)
    (hl : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖U u - U v‖ ≤ M * ‖u-v‖)
    (hf : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      (U u + U v) / 2 ≤ U (midpoint ℝ u v) + C * ‖u-v‖ ^ 2 / 8)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → κ * (t-s) ≤ A t - A s)
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P) (hA : ContinuousAt A P)
    (hmax : ∀ u ∈ feasible (E := E) μ ρ, (∫ x, U (u x) ∂μ) ≤ A (cost μ z B u))
    (u : ℕ → Lp E 2 μ) (hu : ∀ n, u n ∈ feasible μ ρ)
    (hp : Tendsto (fun n => cost μ z B (u n)) atTop (𝓝 P))
    (hn : Tendsto (fun n => ∫ x, U (u n x) ∂μ) atTop (𝓝 (A P))) :
    ∃ v ∈ feasible (E := E) μ ρ, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (u ∘ j) atTop (𝓝 v) ∧ cost μ z B v = P ∧ 0 < cost μ z B v ∧
      (∫ x, U (v x) ∂μ) = A (cost μ z B v) :=
  attain_l2 hz hσ hs hρ hB hM hU hl hf ha hgap hP hA hmax u hu hp hn
