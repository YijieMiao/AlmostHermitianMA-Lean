module

import MAKH

open Set Filter Topology Metric MAKH MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {u : V → ℝ} {x : V} {r a D c : ℝ}
    {L M : V →L[ℝ] ℝ} {A B : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : 0 < r) (ha : 0 ≤ a) (hd : 0 ≤ D)
    (h : ∀ y ∈ ball x r, |u y - Jet.poly x c M B y| ≤ a*r^2)
    (hl : ‖L-M‖ ≤ D*a*r) (hb : ‖A-B‖ ≤ D*a)
    (y : V) (hy : y ∈ ball x r) :
    |u y - Jet.poly x (u x) L A y| ≤ (2 + 2*D)*a*r^2 :=
  move_coefficients hs ha hd h hl hb y hy

example {u : V → ℝ} {x : V} {s a τ ρ : ℝ}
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
        |u y - Jet.poly x (u x) L A y| ≤ (2+2*D)*a * ρ^i * (s*τ^i)^2 :=
  point_jet hs ha ht ht' hr hr' hu h
