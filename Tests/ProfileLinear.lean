module

import MAKH

open MeasureTheory MAKH.Profile
open scoped InnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {ℓ : E} {C ρ B σ : ℝ}
  [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [CompleteSpace E] {h : α → E} {z : α → ℝ}

example {X : E} {t : ℝ} (hX : ‖X‖ = 1) (ht : 0 < t) (hr : t ≤ ρ)
    (hz : MemLp z 2 μ) (hm : (∫ x, z x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    let u := fun x => (t * z x) • X
    MemLp u 2 μ ∧ (∫ x, u x ∂μ) = 0 ∧ (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) ∧
      coeff μ z u = t • X ∧ cost μ z B u = σ ^ 2 * t ^ 2 :=
  linear_trial hX ht hr hz hm hb hσ hs B

example {D : ℝ} (hh : MemLp h 2 μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 < D) (hd : cost μ z B h / 2 ≤ D)
    (hi : Integrable (fun x => U (h x)) μ)
    (ht : ∀ v, ‖v‖ ≤ ρ → U v ≤ ⟪ℓ,v⟫_ℝ + C/2 * ‖v‖ ^ 2) :
    (∫ x, U (h x) ∂μ) / D ≤ C :=
  quotient_upper hh hm hb hB hC hD hd hi ht
