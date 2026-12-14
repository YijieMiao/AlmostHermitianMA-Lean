module

import MAKH

open Set Filter Topology Metric MAKH MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

example {W : Set V} {u : V → ℝ} {s a τ ρ : ℝ}
    (ho : IsOpen W) (hs : 0 < s) (ha : 0 < a) (ht : 0 < τ) (ht' : τ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : ∀ x ∈ W, ∀ y ∈ ball x s, |u y| ≤ a*s^2)
    (h : ∀ x ∈ W, ∀ j : ℕ, ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c L A y| ≤ a * ρ^j * (s*τ^j)^2) :
    let D := (256/τ^2)/(1-ρ)
    (∀ x ∈ W, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
      ‖Jet.d2 u x‖ ≤ (256+D)*a) ∧
    (∀ x ∈ W, ∀ y ∈ W, ∀ i : ℕ, dist x y ≤ s*τ^i/2 →
      ‖Jet.d2 u x - Jet.d2 u y‖ ≤ 256*((2+2*D)*a*ρ^i)) :=
  jets_at_scales ho hs ha ht ht' hr hr' hu h

example {Z : Type*} [NormedAddCommGroup Z]
    {W : Set V} {f : V → Z} {s τ ν K : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (ht' : τ < 1) (hν : 0 < ν) (hK : 0 ≤ K)
    (hb : ∀ x ∈ W, ‖f x‖ ≤ K/2)
    (ho : ∀ x ∈ W, ∀ y ∈ W, ∀ i : ℕ, dist x y ≤ s*τ^i/2 →
      ‖f x - f y‖ ≤ K*(τ^ν)^i)
    (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) :
    ‖f x - f y‖ ≤ K*(2/τ)^ν/s^ν * dist x y ^ ν :=
  geometric_holder hs ht ht' hν hK hb ho x hx y hy

example {W : Set V} {u : V → ℝ} {C ν : ℝ} (ho : IsOpen W) (hν : 0 < ν)
    (h₁ : ∀ x ∈ W, DifferentiableAt ℝ u x)
    (h₂ : ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ u) x)
    (hh : ∀ x ∈ W, ∀ y ∈ W, ‖Jet.d2 u x - Jet.d2 u y‖ ≤ C * dist x y ^ ν) :
    ∀ x ∈ W, ContDiffAt ℝ 2 u x :=
  twice_of_holder ho hν h₁ h₂ hh
