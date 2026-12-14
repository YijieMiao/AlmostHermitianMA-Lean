module

import MAKH

open MeasureTheory MAKH.Profile
open scoped InnerProductSpace

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h R : α → E} {ρ : ℝ}

example : Stationary μ ρ h R ↔
    ∀ Z : α → E, Integrable Z μ → (∫ x, Z x ∂μ) = 0 →
      (∀ᵐ x ∂μ, ‖h x + Z x‖ ≤ ρ) → (∫ x, ⟪R x, Z x⟫_ℝ ∂μ) ≤ 0 := Iff.rfl

example [IsProbabilityMeasure μ] [CompleteSpace E]
    (hh : Integrable h μ) (hR : Integrable R μ)
    (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ) (hv : Stationary μ ρ h R) :
    ∀ᵐ p ∂μ.prod μ, 0 ≤ ⟪R p.1 - R p.2, h p.1 - h p.2⟫_ℝ :=
  exchange_sign hh hR hb hv
