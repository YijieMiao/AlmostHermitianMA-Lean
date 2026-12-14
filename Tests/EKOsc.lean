module

import MAKH

open Set Metric Filter Topology MAKH MAKH.Frozen

example (E Z ι : Type*) [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup Z] [Fintype ι] {A C : ℝ} (ha : 0 < A) (hc : 0 < C) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ ∀ (g : ι → E → ℝ) (H : E → Z),
    (∀ i, ContinuousOn (g i) (ball (0:E) 1)) →
    (∀ i y, y ∈ ball (0:E) 1 → ∀ z ∈ ball (0:E) 1, g i y - g i z ≤ ‖H y-H z‖) →
    (∀ y ∈ ball (0:E) 1, ∀ z ∈ ball (0:E) 1, ∀ b : ℝ, 0 ≤ b →
      (∀ i, g i y - g i z ≤ b) → ‖H y-H z‖ ≤ A*b) →
    (∀ (x : E) (R : ℝ), 0 < R → closedBall x (2*R) ⊆ ball (0:E) 1 →
      ∀ (m : ι → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → g i y ≤ m i) →
      (∀ i, ∃ y ∈ closedBall x (R/8), m i - g i y ≤ B) →
      ∃ z ∈ closedBall x R, ∀ i, m i - g i z ≤ C*B) →
    ∀ (x : E) (R M : ℝ), 0 < R → 0 ≤ M → closedBall x (2*R) ⊆ ball 0 1 →
    (∀ y ∈ closedBall x R, ‖H y‖ ≤ M) →
    (∀ i y, y ∈ closedBall x R → |g i y| ≤ M) →
    ∀ y ∈ closedBall x R, ‖H y - H x‖ ≤ D*M*(‖y-x‖/R)^ν :=
  oscillation_power E Z ι ha hc
