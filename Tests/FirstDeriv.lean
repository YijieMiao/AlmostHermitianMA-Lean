module

import MAKH

open Set Filter MeasureTheory MAKH.Flat
open scoped Real ContDiff

variable {η Ω : ℝ → ℝ} {R r₀ : ℝ}

-- MA §5. One rescaled term, then its complete sum.
example (r : ℝ) (z : ℝ × ℝ) :
    dilate η r z = r ^ 2 * profile η (z.1 / r) (z.2 / r) := rfl

example (hR : 0 < R) (N : ℕ) :
    (fun z : ℝ × ℝ => potential Ω η R N z.1 z.2) =
      fun z => ∑ i ∈ Finset.range (N + 1),
        Ω (R * (1 / 2) ^ i) * dilate η (R * (1 / 2) ^ i) z :=
  potential_decomposition Ω η hR N

example {n : ℕ∞ω} (hf : ContDiff ℝ n η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (hR : 0 < R) (N : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => potential Ω η R N z.1 z.2) :=
  potential_contDiff hf hη Ω hR N

example (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ z : ℝ × ℝ,
      |dilate η r z| ≤ C * r ^ 2 ∧ ‖fderiv ℝ (dilate η r) z‖ ≤ C * r :=
  dilate_bounds hf hη hzero

-- The constant is chosen before Ω, R, N and the evaluation point.
example (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ → ℝ) (r : ℝ), 0 < r →
      MonotoneOn m (Ioc 0 r) → (∀ t ∈ Ioc 0 r, 0 ≤ m t) →
      ∀ (N : ℕ) (z : ℝ × ℝ),
        let U := fun w : ℝ × ℝ => potential m η r N w.1 w.2
        |U z| ≤ 2 * C * m r * r ^ 2 ∧ ‖fderiv ℝ U z‖ ≤ 2 * C * m r * r :=
  potential_c1 hf hη hzero

example (δ : ℝ) (N : ℕ) (z : ℝ × ℝ) :
    normalized Ω η R δ N z = δ * potential Ω η R N z.1 z.2 -
      sSup (range (fun w : ℝ × ℝ => δ * potential Ω η R N w.1 w.2)) := rfl

example (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) (hR : 0 < R)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (N : ℕ) (z : ℝ × ℝ),
      |normalized Ω η R δ N z| + ‖fderiv ℝ (normalized Ω η R δ N) z‖ ≤ |δ| * C :=
  normalized_c1 hf hη hzero hR hm hn

example (δ : ℝ) (N : ℕ) (x y : ℝ) :
    laplacian (fun a b => normalized Ω η R δ N (a, b)) x y / 4 =
      δ * (laplacian (potential Ω η R N) x y / 4) :=
  normalized_laplacian Ω η R δ N x y

example (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hR : R ∈ Ioc 0 r₀)
    (hf : ContDiff ℝ ∞ η) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (normalized Ω η R δ N) ∧
        ∀ z : ℝ × ℝ,
          let U := normalized Ω η R δ N
          let B := fun w : ℝ × ℝ => laplacian (fun a b => U (a, b)) w.1 w.2 / 4
          |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |Real.log (1 + B z)| ≤ 1 ∧
          ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist z w)) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => normalized Ω η R δ N (t, 0))) 0)
        atTop atTop :=
  smooth_local_example hm hc hz hd hR hf hη hzero

-- The local existence theorem has no cutoff hypotheses.
example (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ (φ : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (φ N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ z : ℝ × ℝ,
          let B := fun w : ℝ × ℝ => laplacian (fun a b => φ N (a, b)) w.1 w.2 / 4
          |φ N z| + ‖fderiv ℝ (φ N) z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |Real.log (1 + B z)| ≤ 1 ∧
          ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist z w)) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => φ N (t, 0))) 0) atTop atTop :=
  exists_plane_example hr hm hc hz hd
