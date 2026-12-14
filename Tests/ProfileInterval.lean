module

import MAKH

open Set MeasureTheory MAKH.Profile
open scoped Real InnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {G : E → E} {A : ℝ → ℝ} {h : ℝ → E} {B ρ p L K : ℝ}

example {C k : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hh : MemLp h 2 intervalLaw)
    (hi : Integrable (fun x => U (h x)) intervalLaw)
    (hline : ∀ᵐ x ∂intervalLaw, U (h x) - U 0 ≤ C * ‖h x‖)
    (hlow : k / 4 * cost intervalLaw id B h ≤ (∫ x, U (h x) ∂intervalLaw) - U 0) :
    √(cost intervalLaw id B h) ≤ 4*C/k ∧
    (16*C ≤ k*ρ*√(1/3) → 2*√(cost intervalLaw id B h) / √(1/3) ≤ ρ/2) :=
  interval_radius_bound hk hC hB hh hi hline hlow

example [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hρ : 0 < ρ) (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hgap : 2 * K ≤ p * L * (1 + B))
    (hU : Continuous U) (hG : Continuous G)
    (hDU : ∀ v, ‖v‖ ≤ 2 * ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hsm : ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K * ‖u - v‖)
    (hh : AEStronglyMeasurable h intervalLaw) (hm : (∫ x, h x ∂intervalLaw) = 0)
    (hb : ∀ᵐ x ∂intervalLaw, ‖h x‖ ≤ ρ)
    (hsmall : 2 * √(cost intervalLaw id B h) / √(1/3) ≤ ρ / 2)
    (hA : HasDerivAt A (p * L / 2) (cost intervalLaw id B h))
    (hmax : ∀ u : ℝ → E, Integrable u intervalLaw → (∫ x, u x ∂intervalLaw) = 0 →
      (∀ᵐ x ∂intervalLaw, ‖u x‖ ≤ ρ) →
      (∫ x, U (u x) ∂intervalLaw) - A (cost intervalLaw id B u) ≤
        (∫ x, U (h x) ∂intervalLaw) - A (cost intervalLaw id B h)) :
    let a := coeff intervalLaw id h
    let P := cost intervalLaw id B h
    ∃ (ℓ : E) (g : ℝ → E), Measurable g ∧ g =ᵐ[intervalLaw] h ∧
      (∫ x, ⟪G (g x), g x⟫_ℝ ∂intervalLaw) = p * (L * P) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
        G (g t) = ℓ + (p*L) • ((1+B) • g t - B • (t • a)) ∧
        (p*L*(1+B)) • deriv g t - fderiv ℝ G (g t) (deriv g t) = (p*L*B) • a ∧
        ‖g t‖ ≤ 2 * √P / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * B / (1+B) * ‖a‖ ∧
        ‖deriv g t‖ ≤ 2 * √P / √(1/3) :=
  max_to_smooth_interval hρ hp hL hB hK hgap hU hG hDU hsm hg hh hm hb hsmall hA hmax
