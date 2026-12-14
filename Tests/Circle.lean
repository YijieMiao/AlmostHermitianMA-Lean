module

import MAKH

open Set Filter MeasureTheory MAKH.Flat
open scoped ContDiff

-- MA §5. First elliptic factor, with an arbitrary prescribed amplitude.
example {Ω : ℝ → ℝ} {r₀ κ : ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hk : 0 < κ) :
    ∃ (φ : ℕ → Two → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (lift2 (φ N)) ∧ sSup (range (φ N)) = 0 ∧
        ∀ z : ℝ × ℝ,
          let U := lift2 (φ N)
          let B := fun w : ℝ × ℝ => laplacian (fun a b => U (a, b)) w.1 w.2 / 4
          |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |B z| ≤ κ ∧
          |Real.log (1 + B z)| ≤ 1 ∧ |Real.log (1 + B z)| ≤ κ ∧
          ∀ w : ℝ × ℝ, dist (wrap z) (wrap w) ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist (wrap z) (wrap w))) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => lift2 (φ N) (t, 0))) 0)
        atTop atTop :=
  exists_circle_example hr hm hc hz hd hk
