module

import MAKH

open Filter Topology MeasureTheory Set MAKH MAKH.Profile
open scoped ContDiff Real InnerProductSpace

example {Ω : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t ↦ √(Ω t)/t) (Ioc 0 R)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      IntegrableOn (fun t ↦ θ t / t) (Ioc 0 (R/2)) ∧
      (fun r ↦ √(Ω r + r)) =o[𝓝[>] 0] θ ∧
      ∀ C : ℝ, 0 ≤ C → ∀ᶠ r in 𝓝[>] 0,
        let ψ := gaugePsi θ 2
        let p := fun t ↦ t * deriv ψ t / ψ t
        p r = 2 - θ r ∧ r * deriv p r ≤ 0 ∧ 2*C*√(Ω r+r) < 2 - p r :=
  second_order_scale hR hm hn (dini_half.mpr hi)

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : ℝ → E} {U : E → ℝ} (ℓ : E) {p L B r ε C : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hr : 0 < r)
    (hh : MemLp h 2 intervalLaw) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hi : Integrable (fun z ↦ U (h z)) intervalLaw)
    (hs : cost intervalLaw id B h = r^2)
    (hD : (∫ z, U (h z) ∂intervalLaw) - U 0 = L*r^2)
    (he : ∀ᵐ z ∂intervalLaw, U (h z) - U 0 - ⟪ℓ,h z⟫_ℝ - p*L/2 * ‖h z‖^2 ≤ C * (L*r^2) * ε) :
    2 - p ≤ 2 * C * ε :=
  average_residual hp hL hB hr hh hm hi hs hD he
