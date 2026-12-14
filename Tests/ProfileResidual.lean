module

import MAKH

open Set MAKH.Profile
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {G : E → E} {h : ℝ → E} {ℓ a : E} {ρ K q B d δ : ℝ}

example (U : E → ℝ) (ℓ : E) (q : ℝ) (v : E) :
    radialResidual U ℓ q v = U v - U 0 - ⟪ℓ,v⟫_ℝ - q/2 * ‖v‖^2 := rfl

example {v : E} (hu : HasFDerivAt U (innerSL ℝ (G v)) v) (ℓ : E) (q : ℝ) :
    HasFDerivAt (radialResidual U ℓ q) (innerSL ℝ (G v - ℓ - q • v)) v :=
  radialResidual_deriv hu ℓ q

example {v : E} {z : ℝ}
    (hu : HasFDerivAt U (innerSL ℝ (G v)) v)
    (he : G v = ℓ + q • ((1+B) • v - B • (z • a))) :
    HasFDerivAt (radialResidual U ℓ q) (innerSL ℝ ((q*B) • (v - z • a))) v :=
  radialResidual_euler hu he

example (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1, G (h z) = ℓ + q • ((1+B) • h z - B • (z • a)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ d)
    (hr : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • a‖ ≤ δ)
    (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖fderiv ℝ (radialResidual U ℓ q) (h z)‖ ≤ q*B*δ ∧
    |radialResidual U ℓ q (h z) - radialResidual U ℓ q (h 0)| ≤ q*B*δ*d :=
  radialResidual_variation hq hB hDU hb he hc hd hr z hz

example {b : E}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hb : ‖b‖ ≤ ρ) (he : G b = ℓ + q • ((1+B) • b)) (hr : ‖b‖ ≤ δ) :
    |radialResidual U ℓ q b| ≤ (q*B+K+q)*δ^2 :=
  radialResidual_origin hq hB hK hDU hg hb he hr

example (hq : 0 ≤ q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1, G (h z) = ℓ + q • ((1+B) • h z - B • (z • a)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, DifferentiableAt ℝ h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ d)
    (hr : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • a‖ ≤ δ)
    (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) :
    |radialResidual U ℓ q (h z)| ≤ q*B*δ*d + (q*B+K+q)*δ^2 :=
  radialResidual_bound hq hB hK hDU hg hb he hc hd hr z hz
