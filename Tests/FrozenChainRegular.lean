module

import MAKH

open Set Filter Topology Metric MAKH MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {τ ν : ℝ} (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ (W : Set V) (u : V → ℝ) (s a : ℝ),
    IsOpen W → 0 < s → 0 < a →
    (∀ x ∈ W, ∀ y ∈ ball x s, |u y| ≤ a) →
    (∀ x ∈ W, ∀ j : ℕ, ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c L A y| ≤ a * (τ^ν)^j * (τ^j)^2) →
    (∀ x ∈ W, ContDiffAt ℝ 2 u x ∧ ‖Jet.d2 u x‖ ≤ D * a / s^2) ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖Jet.d2 u x - Jet.d2 u y‖ ≤ D * a / (s^(2+ν)) * dist x y ^ ν) :=
  all_jets hτ ht hν
