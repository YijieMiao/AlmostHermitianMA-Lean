module

import MAKH

open MeasureTheory MAKH.Profile
open scoped InnerProductSpace Real

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : α → E} {z : α → ℝ} {σ q B : ℝ}

example : coeff μ z h = (∫ x, z x ^ 2 ∂μ)⁻¹ • (∫ x, z x • h x ∂μ) := rfl

example : cost μ z B h = (∫ x, ‖h x‖ ^ 2 ∂μ) + B *
    ∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ := rfl

example (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    (∫ x, z x • h x ∂μ) = σ ^ 2 • coeff μ z h :=
  coeff_moment hσ hs

variable [CompleteSpace E]

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) :
    (∫ x, z x • (h x - z x • coeff μ z h) ∂μ) = 0 :=
  orthogonal_moment hz hh hσ hs

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (b : E) :
    (∫ x, ‖h x - z x • b‖ ^ 2 ∂μ) =
      (∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ) + σ ^ 2 * ‖coeff μ z h - b‖ ^ 2 :=
  projection_identity hz hh hσ hs b

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    cost μ z B h = (1 + B) * (∫ x, ‖h x‖ ^ 2 ∂μ) - B * σ ^ 2 * ‖coeff μ z h‖ ^ 2 ∧
    cost μ z B h = σ ^ 2 * ‖coeff μ z h‖ ^ 2 +
      (1 + B) * (∫ x, ‖h x - z x • coeff μ z h‖ ^ 2 ∂μ) :=
  cost_identity hz hh hσ hs B

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (hB : 0 ≤ B) :
    (∫ x, ‖h x‖ ^ 2 ∂μ) ≤ cost μ z B h ∧
    cost μ z B h ≤ (1+B) * (∫ x, ‖h x‖ ^ 2 ∂μ) ∧
    σ * ‖coeff μ z h‖ ≤ √(cost μ z B h) :=
  cost_bounds hz hh hσ hs hB

example [IsProbabilityMeasure μ]
    (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hm : (∫ x, h x ∂μ) = 0)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) {G : E → E} {ℓ : E}
    (hel : ∀ᵐ x ∂μ, G (h x) = ℓ + q • ((1+B) • h x - B • (z x • coeff μ z h))) :
    (∫ x, ⟪G (h x), h x⟫_ℝ ∂μ) = q * cost μ z B h :=
  radial_identity hz hh hm hσ hs hel
