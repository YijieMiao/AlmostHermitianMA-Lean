module

import MAKH

open Set Filter Topology Metric MAKH MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {s τ r : ℝ} (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1)
    (hr : 0 < r) (n : ℕ) (hn : r ≤ s*τ^n/2) :
    ∃ i : ℕ, n ≤ i ∧ r ≤ s*τ^i/2 ∧ τ/2 * (s*τ^i) < r :=
  adjacent_radius hs ht ht' hr n hn

example {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : V → Z} {L : V →L[ℝ] Z} {W : Set V} {x : V} {s τ : ℝ} {b : ℕ → ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1)
    (hx : W ∈ 𝓝 x) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ i : ℕ, ∀ y ∈ W, dist y x ≤ s*τ^i/2 →
      ‖f y - f x - L (y-x)‖ ≤ b i * (s*τ^i)) : HasFDerivAt f L x :=
  derivative_from_scales hs ht ht' hx hb h

example {u : V → ℝ} {x : V} {L : V →L[ℝ] ℝ}
    {A : V →L[ℝ] V →L[ℝ] ℝ} {s τ ρ C : ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht' : τ < 1) (hr : 0 < ρ) (hr' : ρ < 1)
    (hc : 0 ≤ C)
    (h : ∀ i : ℕ, ∀ y ∈ ball x (s*τ^i),
      |u y - Jet.poly x (u x) L A y| ≤ C * ρ^i * (s*τ^i)^2) : HasFDerivAt u L x :=
  first_from_expansion hs ht ht' hr hr' hc h

example {u : V → ℝ} {x y : V} {L M : V →L[ℝ] ℝ}
    {A B : V →L[ℝ] V →L[ℝ] ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hd : dist y x ≤ s/2) (hA : ∀ z w, A z w = A w z) (hB : ∀ z w, B z w = B w z)
    (hx : ∀ z ∈ ball x s, |u z - Jet.poly x (u x) L A z| ≤ a*s^2)
    (hy : ∀ z ∈ ball y s, |u z - Jet.poly y (u y) M B z| ≤ a*s^2) :
    ‖M-L-A (y-x)‖ ≤ 8*a*s ∧ ‖B-A‖ ≤ 256*a :=
  compare_expansions hs ha hd hA hB hx hy
