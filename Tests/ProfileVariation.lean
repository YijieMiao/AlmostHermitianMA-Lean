module

import MAKH

open MeasureTheory MAKH.Profile
open scoped InnerProductSpace Real

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h Z : α → E} {z : α → ℝ} {σ q B ρ : ℝ}

example (hz : MemLp z 2 μ) (hh : MemLp h 2 μ) (hZ : MemLp Z 2 μ)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) :
    HasDerivAt (fun t : ℝ => cost μ z B (fun x => h x + t • Z x))
      (2 * ∫ x, ⟪(1+B) • h x - B • (z x • coeff μ z h), Z x⟫_ℝ ∂μ) 0 :=
  cost_deriv hz hh hZ hσ hs B

variable [IsProbabilityMeasure μ] {U : E → ℝ} {G : E → E} {A : ℝ → ℝ} {M : ℝ}

example (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hM : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M)
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hi : Integrable (fun x => U (h x)) μ)
    (hA : HasDerivAt A (q / 2) (cost μ z B h))
    (hmax : ∀ u : α → E, Integrable u μ → (∫ x, u x ∂μ) = 0 →
      (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) → (∫ x, U (u x) ∂μ) - A (cost μ z B u) ≤
        (∫ x, U (h x) ∂μ) - A (cost μ z B h)) :
    Stationary μ ρ h (fun x => residual G q B (coeff μ z h) (z x) (h x)) :=
  stationary_of_max hU hG hDU hM hz hσ hs hh hm hb hi hA hmax

-- MA §3.1, the maximum inequality through the scale identity.
example {p L K : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ p * L * (1 + B))
    (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hM : ∀ v, ‖v‖ ≤ 2 * ρ → ‖G v‖ ≤ M)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hz : Integrable z μ) (hzm : (∫ x, z x ∂μ) = 0) (hzb : ∀ᵐ x ∂μ, |z x| ≤ 1)
    (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hh : Integrable h μ) (hm : (∫ x, h x ∂μ) = 0) (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ρ)
    (hi : Integrable (fun x => U (h x)) μ)
    (hsmall : 2 * √(cost μ z B h) / σ ≤ ρ / 2)
    (hA : HasDerivAt A (p * L / 2) (cost μ z B h))
    (hmax : ∀ u : α → E, Integrable u μ → (∫ x, u x ∂μ) = 0 →
      (∀ᵐ x ∂μ, ‖u x‖ ≤ ρ) → (∫ x, U (u x) ∂μ) - A (cost μ z B u) ≤
        (∫ x, U (h x) ∂μ) - A (cost μ z B h)) :
    let a := coeff μ z h
    let P := cost μ z B h
    (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖h x - h y‖ ≤ 2 * B / (1 + B) * ‖a‖ * |z x - z y|) ∧
    (∀ᵐ x ∂μ, ‖h x‖ ≤ 2 * √P / σ) ∧
    (∃ ℓ : E, ∀ᵐ x ∂μ, G (h x) = ℓ + (p*L) • ((1+B) • h x - B • (z x • a))) ∧
    (∫ x, ⟪G (h x), h x⟫_ℝ ∂μ) = p * (L * P) :=
  max_to_euler_and_radial hρ hp hL hB hK hgap hU hG hDU hM hg hz hzm hzb hσ hs hh hm hb
    hi hsmall hA hmax
