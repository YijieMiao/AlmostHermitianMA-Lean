module

import MAKH

open Set Filter MeasureTheory MAKH.Profile
open scoped ContDiff

-- MA §3.1. Smoothness on the support includes endpoints, with an ordinary derivative.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure ℝ} {h : ℝ → E}
    {ρ r q B K : ℝ} {G : E → E} {ℓ a : E}
    (hr : r < ρ) (hq : 0 < q) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ q * (1+B))
    (hG : ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : ∀ᵐ t ∂μ, ‖h t‖ ≤ r)
    (hel : ∀ᵐ t ∂μ, G (h t) = ℓ + q • ((1+B) • h t - B • (t • a))) :
    ∃ g : ℝ → E, Measurable g ∧ g =ᵐ[μ] h ∧
      ∀ t ∈ μ.support, ‖g t‖ ≤ r ∧ ContDiffAt ℝ ∞ g t ∧
        G (g t) = ℓ + q • ((1+B) • g t - B • (t • a)) ∧
        (q * (1+B)) • deriv g t - fderiv ℝ G (g t) (deriv g t) = (q * B) • a ∧
        ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ :=
  smooth_euler_ode hr hq hB hK hgap hG hg hh hel
