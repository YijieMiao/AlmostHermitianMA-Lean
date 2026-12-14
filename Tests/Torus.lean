module

import MAKH

open MAKH MAKH.Flat Set Filter MeasureTheory
open scoped Manifold ContDiff

-- Proposition 5.1. No smooth data, periodicity, norm bound or sequence
-- is supplied to the construction. All forms here are actual exterior powers.
example {n : ℕ} (hn : 2 ≤ n) {Ω : ℝ → ℝ} {r₀ : ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ContinuousOn Ω (Icc 0 r₀))
    (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ φ F : ℕ → Torus n → ℝ,
      (∀ N, ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (φ N) ∧
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (F N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ p, exterior (omega (φ N) p) ^ n =
          Real.exp (F N p + 0) • (exterior (background (n := n))) ^ n ∧
          (∀ X : Cover n, X ≠ 0 → 0 < omega (φ N) p X (complexJ n X)) ∧
          (∀ X : Cover n, (1/2:ℝ) * background X (complexJ n X) ≤ omega (φ N) p X (complexJ n X) ∧
            omega (φ N) p X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X)) ∧
          ∀ q, flatDist p q ≤ r₀ → |F N p - F N q| ≤ Ω (flatDist p q)) ∧
      BddAbove (range (fun N => sSup (range fun p => |F N p|) +
        (sSup (range fun p => |φ N p|) + sSup (range (gradSize (φ N)))))) ∧
      Tendsto (fun N => hessSup (φ N)) atTop atTop :=
  MAKH.Flat.torus_example hn hr hm hc hq hz hd
