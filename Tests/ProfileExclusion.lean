module

import MAKH

open Filter Topology MeasureTheory Set MAKH MAKH.Profile
open scoped ContDiff Real InnerProductSpace

example {θ : ℝ → ℝ} {R r M L : ℝ} (hc : ContinuousOn θ (Ioi 0))
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) (hr : r ∈ Ioo 0 R)
    (hweight : M * (r^2 * Real.exp (-gaugeI θ r)) = L*r^2) :
    HasDerivAt (fun P ↦ M * (P * Real.exp (-gaugeI θ √P))) ((2-θ r)*L/2) (r^2) :=
  penalty_derivative hc hi hr (by simpa [penalty,Real.sqrt_sq hr.1.le] using hweight)

-- The cutoff precedes all varying functions and scales. The original
-- Hessian is the derivative of the inner-product gradient G.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (b : OrthonormalBasis (Fin (2*n)) ℝ E) {R : ℝ} {Ω : ℝ → ℝ}
    (hR : 0 < R) (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hD : IntegrableOn (fun t ↦ √(Ω t)/t) (Ioc 0 R)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      IntegrableOn (fun t ↦ θ t/t) (Ioc 0 (R/2)) ∧
      (fun r ↦ √(Ω r+r)) =o[𝓝[>] 0] θ ∧
      ∀ B K W : ℝ, 0 ≤ B → 0 ≤ K → 0 ≤ W →
      ∀ᶠ r in 𝓝[>] 0,
        let ε := √(Ω r+r)
        let p := 2-θ r
        ¬ ∃ (ρ L M : ℝ) (U : E → ℝ) (G : E → E) (h : ℝ → E),
          0 < ρ ∧ 1 ≤ p ∧ 0 < L ∧ ε ≤ 1 ∧ 2*(K*L) ≤ p*L*(1+B) ∧
          Continuous U ∧ Continuous G ∧
          (∀ v, ‖v‖ ≤ 2*ρ → HasFDerivAt U (innerSL ℝ (G v)) v) ∧
          (∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ G u) ∧
          (∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K*L*‖u-v‖) ∧
          AEStronglyMeasurable h intervalLaw ∧ (∫ z, h z ∂intervalLaw) = 0 ∧
          (∀ᵐ z ∂intervalLaw, ‖h z‖ ≤ ρ) ∧ cost intervalLaw id B h = r^2 ∧
          (∫ z, U (h z) ∂intervalLaw) - U 0 = L*r^2 ∧
          M * penalty θ (r^2) = L*r^2 ∧ 2*r/√(1/3) ≤ ρ/2 ∧
          (∀ u : ℝ → E, Integrable u intervalLaw → (∫ z, u z ∂intervalLaw) = 0 →
            (∀ᵐ z ∂intervalLaw, ‖u z‖ ≤ ρ) →
            (∫ z, U (u z) ∂intervalLaw) - U 0 ≤ M * penalty θ (cost intervalLaw id B u)) ∧
          √(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
            (b i)‖^2 ∂intervalLaw) ≤ W*L*ε := by
  obtain ⟨θ,hc,hmθ,hi,ho,he⟩ := no_small_max b hR hm hn (dini_half.mpr hD)
  refine ⟨θ,hc,hmθ,hi,ho,fun B K W hB hK hW ↦ ?_⟩
  filter_upwards [he B K W hB hK hW] with r hr
  intro ε p
  rintro ⟨ρ,L,M,U,G,h,hρ,hp,hL,hε,hgap,hU,hG,hDU,hs,hg,hh,hmean,hb,hcost,
    hval,hweight,hrho,hmax,hvar⟩
  exact hr ρ L M U G h hρ hp hL hε hgap hU hG hDU hs hg hh hmean hb hcost
    hval hweight hrho hmax hvar
