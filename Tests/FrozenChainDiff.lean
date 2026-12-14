module

import MAKH

open Set Filter Topology Metric MAKH MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example (p : V) (c : ℝ) (L : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ x y, A x y = A y x)
    (x v : V) (r : ℝ) :
    Jet.poly p c L A (x + r • v) - Jet.poly p c L A (x - r • v) =
      2*r * (L v + A (x-p) v) :=
  poly_centered_first p c L A hA x v r

example {p q x : V} {c b r a : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a)
    (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (h : ∀ y ∈ ball x (r/2), |Jet.poly p c L A y - Jet.poly q b M B y| ≤ a*r^2) :
    ‖(L + A (x-p)) - (M + B (x-q))‖ ≤ 4*a*r ∧ ‖A-B‖ ≤ 128*a :=
  coefficients hs ha hA hB h

example {u : V → ℝ} {x : V} {c b r a τ ρ : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a) (ht : 0 < τ) (ht' : τ < 1) (hρ : ρ ≤ 1)
    (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (h : ∀ y ∈ ball x r, |u y - Jet.poly x c L A y| ≤ a*r^2)
    (h' : ∀ y ∈ ball x (r*τ), |u y - Jet.poly x b M B y| ≤ a*ρ*(r*τ)^2) :
    ‖L-M‖ ≤ (256/τ^2)*a*r ∧ ‖A-B‖ ≤ (256/τ^2)*a :=
  coefficient_step hs ha ht ht' hρ hA hB h h'

example {Z : Type*} [NormedAddCommGroup Z] [CompleteSpace Z]
    {f : ℕ → Z} {r C : ℝ} (hr : r < 1)
    (h : ∀ n, ‖f n - f (n+1)‖ ≤ C * r^n) :
    ∃ z : Z, Tendsto f atTop (𝓝 z) ∧ ∀ i, ‖z - f i‖ ≤ C * r^i / (1-r) :=
  geometric_limit hr h
