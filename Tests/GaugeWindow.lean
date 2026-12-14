module

import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH Set Filter Topology MeasureTheory
open scoped ContDiff

example (θ : ℝ → ℝ) (x : ℝ) (hx : 0 < x) :
    gaugeI θ x = ∫ t in Ioc 0 x, θ t / t := by
  exact intervalIntegral.integral_of_le hx.le

example (θ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    gaugePsi θ j x = x ^ j * Real.exp (-(∫ t in (0 : ℝ)..x, θ t / t)) := rfl

example (ρ : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hm : MonotoneOn ρ (Ioc 0 R)) (hsq : ∀ x ∈ Ioc 0 R, √x ≤ ρ x)
    (hD : IntegrableOn (fun x => ρ x / x) (Ioc 0 R)) :
    ∃ θ : ℝ → ℝ, IntegrableOn (fun t => θ t / t) (Ioc 0 (R / 2)) ∧
      ρ =o[𝓝[>] 0] θ ∧ Tendsto (fun t => t * deriv θ t) (𝓝[>] 0) (𝓝 0) ∧
      ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ R / 2 ∧
        ContDiffOn ℝ ∞ θ (Ioo 0 δ) ∧ MonotoneOn θ (Ioo 0 δ) ∧
        ∀ r ∈ Ioo 0 δ, 0 < θ r ∧
          c * √r ≤ (∫ t in (0 : ℝ)..r, θ t / t) ∧ ∀ j : ℕ, j = 1 ∨ j = 2 →
            let ψ := fun x : ℝ => x ^ j * Real.exp (-(∫ t in (0 : ℝ)..x, θ t / t))
            let p := fun x => x * deriv ψ x / ψ x
            0 < ψ r ∧ p r = (j : ℝ) - θ r ∧
            r ^ 2 * deriv (deriv ψ) r / ψ r = r * deriv p r + p r ^ 2 - p r ∧
            r * deriv p r ≤ 0 := by
  obtain ⟨θ, hs, hmono, hθ, hi, ho, hd, ⟨c, hc, hI⟩, hpq⟩ := scale_lemma hR hm hsq hD
  obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hI.and ((hpq 1 (.inl rfl)).and (hpq 2 (.inr rfl))))
  refine ⟨θ, hi, ho, hd, c, min a (R/2), hc, lt_min ha (half_pos hR), min_le_right _ _,
    hs.mono (fun _ hx => hx.1), hmono.monotoneOn _, ?_⟩
  intro r hr
  obtain ⟨hIr, h1, h2⟩ := hsub (show r ∈ Ioo 0 a from ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
  refine ⟨hθ _ hr.1, hIr, ?_⟩
  intro j hj
  refine ⟨gaugePsi_pos θ j hr.1, ?_⟩
  rcases hj with rfl | rfl
  · exact h1
  · exact h2
assert_no_sorry MAKH.scale_lemma
#print axioms MAKH.scale_lemma
#print axioms MAKH.gaugeI
#print axioms MAKH.gaugePsi
#print MAKH.scale_lemma
