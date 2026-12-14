module

import MAKH

open MAKH.Jet Filter Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (x y : E) (c d : ℝ) (L M : E →L[ℝ] ℝ)
    (P Q : E →L[ℝ] E →L[ℝ] ℝ) (s a : ℝ) (u : E → ℝ)
    (hs : 0 < s) (hxy : dist x y ≤ s/2)
    (hx : ∀ z ∈ ball x s, |u z - poly x c L P z| ≤ a*s^2)
    (hy : ∀ z ∈ ball y s, |u z - poly y d M Q z| ≤ a*s^2)
    (v : E) (hv : ‖v‖ = 1) : |P v v - Q v v| ≤ 128*a :=
  common_ball hs hxy hx hy v hv.le

example {x : E} {u : E → ℝ} {s τ D : ℝ} {a c : ℕ → ℝ}
    {L : ℕ → E →L[ℝ] ℝ} {P : ℕ → E →L[ℝ] E →L[ℝ] ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht1 : τ < 1) (ha : ∀ i, 0 ≤ a i) (hS : Summable a)
    (hu : ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hsym : ∀ i v w, P i v w = P i w v)
    (hp : ∀ i z, z ∈ ball x (s*τ^i) → |u z - poly x (c i) (L i) (P i) z| ≤ a i*(s*τ^i)^2)
    (hstep : ∀ i, ‖P (i+1) - P i‖ ≤ D*a i) :
    Tendsto P atTop (𝓝 (fderiv ℝ (fderiv ℝ u) x)) ∧
    ∀ i, ‖fderiv ℝ (fderiv ℝ u) x - P i‖ ≤ D * ∑' j, a (i+j) :=
  jet_tail hs ht ht1 ha hS hu hsym hp hstep
