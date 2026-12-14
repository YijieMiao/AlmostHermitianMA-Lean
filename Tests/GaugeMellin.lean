module

import MAKH
import Mathlib.Util.AssertNoSorry

open Set Filter MeasureTheory Topology
open scoped ContDiff
noncomputable section
namespace MAKH.MellinGauge

variable {f ζ : ℝ → ℝ} {r R : ℝ}

example : ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ Ioo 1 2 ∧
    (∀ x, 0 ≤ ζ x) ∧ (∫ x in Ioc (1:ℝ) 2, ζ x) = 1 :=
  exists_kernel

example (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2)
    (hn : ∀ s, 0 ≤ ζ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (g : ℝ → ℝ), MonotoneOn g (Ioc 0 R) →
      (∀ t ∈ Ioc 0 R, 0 ≤ g t) → IntegrableOn (fun t => g t / t) (Ioc 0 R) →
      ∀ r ∈ Ioo 0 (R/2), 0 ≤ r * deriv (fun x => ∫ s in Ioc (1:ℝ) 2, g (s*x) * ζ s) r ∧
        r * deriv (fun x => ∫ s in Ioc (1:ℝ) 2, g (s*x) * ζ s) r ≤ C * g (2*r) :=
  smooth_deriv_bound hζ h hn

example (hi : IntegrableOn (fun t => f t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hr : r ∈ Ioo 0 (R/2)) :
    r * deriv (fun x => ∫ s in Ioc (1:ℝ) 2, f (s*x) * ζ s) r =
      -(∫ s in Ioc (1:ℝ) 2, f (s*r) * (ζ s + s * deriv ζ s)) :=
  smooth_identity hi hζ h hr

example {ρ : ℝ → ℝ} (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hl : ∀ t ∈ Ioc 0 R, √t ≤ ρ t) (hi : IntegrableOn (fun t => ρ t / t) (Ioc 0 R))
    (hζ : ContDiff ℝ ∞ ζ) (h : tsupport ζ ⊆ Ioo 1 2) (hn : ∀ s, 0 ≤ ζ s)
    (h1 : (∫ s in Ioc (1:ℝ) 2, ζ s) = 1) :
    ∃ a : ℕ → ℝ, StrictAnti a ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ i, a i ∈ Ioc 0 R ∧
        (∫ t in Ioc 0 R, min (ρ t) (ρ (a i)) / t) ≤ (1/2:ℝ)^(i+1)) ∧
      let g := fun x => ∑' i : ℕ, min (ρ x) (ρ (a i))
      let θ := fun x => ∫ s in Ioc (1:ℝ) 2, g (s*x) * ζ s
      ContDiffOn ℝ ∞ θ (Ioo 0 (R/2)) ∧ MonotoneOn θ (Ioc 0 (R/2)) ∧
      (∀ r ∈ Ioc 0 (R/2), 0 < θ r ∧ g r ≤ θ r ∧ θ r ≤ g (2*r)) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧ ρ =o[𝓝[>] 0] θ ∧
      (∀ r ∈ Ioo 0 (R/2), r * deriv θ r =
        -(∫ s in Ioc (1:ℝ) 2, g (s*r) * (ζ s + s * deriv ζ s))) ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Ioc 0 (R/2), Real.log 2 * θ (r/2) ≤ ∫ s in (0:ℝ)..r, θ s/s :=
  of_raw hR hm hl hi hζ h hn h1

end MAKH.MellinGauge

assert_no_sorry MAKH.MellinGauge.smooth
#print axioms MAKH.MellinGauge.smooth
assert_no_sorry MAKH.MellinGauge.delta
#print axioms MAKH.MellinGauge.delta
assert_no_sorry MAKH.MellinGauge.smooth_deriv
#print axioms MAKH.MellinGauge.smooth_deriv
assert_no_sorry MAKH.MellinGauge.smooth_regular
#print axioms MAKH.MellinGauge.smooth_regular
assert_no_sorry MAKH.MellinGauge.smooth_identity
#print axioms MAKH.MellinGauge.smooth_identity
assert_no_sorry MAKH.MellinGauge.exists_kernel
#print axioms MAKH.MellinGauge.exists_kernel
assert_no_sorry MAKH.MellinGauge.smooth_mono
#print axioms MAKH.MellinGauge.smooth_mono
assert_no_sorry MAKH.MellinGauge.smooth_bounds
#print axioms MAKH.MellinGauge.smooth_bounds
assert_no_sorry MAKH.MellinGauge.smooth_dini
#print axioms MAKH.MellinGauge.smooth_dini
assert_no_sorry MAKH.MellinGauge.gauge_lower
#print axioms MAKH.MellinGauge.gauge_lower
assert_no_sorry MAKH.MellinGauge.smooth_deriv_bound
#print axioms MAKH.MellinGauge.smooth_deriv_bound
assert_no_sorry MAKH.MellinGauge.smooth_deriv_limit
#print axioms MAKH.MellinGauge.smooth_deriv_limit
assert_no_sorry MAKH.MellinGauge.of_raw
#print axioms MAKH.MellinGauge.of_raw
