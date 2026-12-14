module

public import MAKH.ScaleCalculus
public import MAKH.DiniMajorant

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace MAKH

/-- MA Lemma 2.2. The dyadic interpolation extends the requested
positive germ to a positive smooth function on the open half-line. -/
theorem scale_lemma {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn ρ (Ioc 0 R)) (hl : ∀ r ∈ Ioc 0 R, √r ≤ ρ r)
    (hi : IntegrableOn (fun t => ρ t / t) (Ioc 0 R)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      (∀ r, 0 < r → 0 < θ r) ∧ IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      ρ =o[𝓝[>] 0] θ ∧ Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] 0, c * √r ≤ gaugeI θ r) ∧
      ∀ j : ℕ, j = 1 ∨ j = 2 → ∀ᶠ r in 𝓝[>] 0,
        let ψ := gaugePsi θ j
        let p := fun t => t * deriv ψ t / ψ t
        p r = (j : ℝ) - θ r ∧
        r^2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^2 - p r ∧
        r * deriv p r ≤ 0 :=
  by
    obtain ⟨θ, hs, hmo, hp, hint, hlo, hd, hlow⟩ := dini_majorant hR hm hl hi
    exact ⟨θ, hs, hmo, hp, hint, hlo, hd, gauge_calculus (half_pos hR) hs hmo hint hlow⟩

end MAKH
