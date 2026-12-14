module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Flat
variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}

example {φ F : Torus n → ℝ} {b : ℝ}
    (hφ : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ)
    (he : ∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n)
    (hp : ∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X))
    (ht : ∀ p, trace (omega φ p) ≤ T) :
    ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ F :=
  smooth_data_of_equation hφ he hp ht

example (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T) :
    (∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → hessSup φ ≤ C) ↔
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) :=
  prescribed_trace_no_data_smooth_iff hn hr hm hq hz hk ht

end MAKH.Flat

assert_no_sorry MAKH.Flat.smooth_data_of_equation
#print axioms MAKH.Flat.smooth_data_of_equation
assert_no_sorry MAKH.Flat.prescribed_trace_no_data_smooth_iff
#print axioms MAKH.Flat.prescribed_trace_no_data_smooth_iff
