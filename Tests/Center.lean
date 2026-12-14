module

import MAKH

open Set Filter MeasureTheory MAKH.Flat
open scoped Real

variable {η ω : ℝ → ℝ} {R r₀ : ℝ}

-- MA §5, local formula before the zero extension.
example (N : ℕ) (x y : ℝ) :
    potential ω η R N x y = (x ^ 2 - y ^ 2) * ∑ i ∈ Finset.range (N + 1),
      ω (R * (1 / 2) ^ i) * η (√(x ^ 2 + y ^ 2) / (R * (1 / 2) ^ i)) := rfl

example (U : ℝ → ℝ → ℝ) (x y : ℝ) :
    laplacian U x y =
      deriv (deriv (fun t => U t y)) x + deriv (deriv (fun t => U x t)) y := rfl

example (x y : ℝ) :
    profile η x y = (x ^ 2 - y ^ 2) * η (√(x ^ 2 + y ^ 2)) := rfl

example (x y : ℝ) :
    beta η x y = laplacian (profile η) x y / 4 := rfl

-- The center identities use only the interval on which η is constant.
example (hR : 0 < R) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (N : ℕ) (a b δ c : ℝ) :
    deriv (deriv (fun t => δ * potential ω η R N (a * t) (b * t) - c)) 0 =
      δ * (a ^ 2 - b ^ 2) * (2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)) :=
  center_direction ω hR hη N a b δ c

example (hR : 0 < R) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) :
    deriv (deriv (fun t => potential ω η R N t 0)) 0 =
        2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i) ∧
    deriv (deriv (potential ω η R N 0)) 0 =
        -(2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)) :=
  center_partials ω hR hη N

example (hR : 0 < R) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) :
    laplacian (potential ω η R N) 0 0 = 0 :=
  center_laplacian ω hR hη N

example (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀))
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) :
    Tendsto (fun N : ℕ => deriv (deriv (fun t => potential ω η R N t 0)) 0)
      atTop atTop :=
  center_xx_tendsto hR hle hm hnn hd hη

example (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀))
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) {δ : ℝ} (hδ : 0 < δ) (c : ℕ → ℝ) :
    Tendsto (fun N : ℕ => deriv (deriv (fun t => δ * potential ω η R N t 0 - c N)) 0)
      atTop atTop :=
  normalized_center_xx_tendsto hR hle hm hnn hd hη hδ c

-- MA §5, Laplacian and scaling cancellation.
example {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) (hf : ContDiff ℝ 2 η) :
    laplacian (profile η) x y =
      (x ^ 2 - y ^ 2) * (deriv (deriv η) (√(x ^ 2 + y ^ 2)) +
        5 * deriv η (√(x ^ 2 + y ^ 2)) / √(x ^ 2 + y ^ 2)) :=
  laplacian_profile h hf

example (hf : ContDiff ℝ 2 η) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) {x y : ℝ} (hn : beta η x y ≠ 0) :
    √(x ^ 2 + y ^ 2) ∈ Ioo (1 / 2 : ℝ) 1 :=
  beta_support hf hη hzero hn

example (hR : 0 < R) (hf : ContDiff ℝ 2 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (N : ℕ) (x y : ℝ) :
    laplacian (potential ω η R N) x y / 4 =
      ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i) *
        beta η (x / (R * (1 / 2) ^ i)) (y / (R * (1 / 2) ^ i)) :=
  laplacian_potential ω hR hf hη N x y

example (hR : 0 < R) (hf : ContDiff ℝ 2 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) (i : ℕ)
    {x y : ℝ} (hn : beta η (x / (R * (1 / 2) ^ i)) (y / (R * (1 / 2) ^ i)) ≠ 0) :
    √(x ^ 2 + y ^ 2) ∈ Ioc (R * (1 / 2) ^ (i + 1)) (R * (1 / 2) ^ i) :=
  scaled_beta_support hR hf hη hzero i hn

example (hf : ContDiff ℝ 3 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => beta η z.1 z.2) :=
  beta_contDiff hf hη hzero

example (hf : ContDiff ℝ 3 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x y, |beta η x y| ≤ C) ∧
      ∀ r : ℝ, 0 < r → ∀ z w : ℝ × ℝ,
        |beta η (z.1 / r) (z.2 / r) - beta η (w.1 / r) (w.2 / r)| ≤
          C * (dist z w / r) :=
  beta_bounds hf hη hzero

-- Joint assertion in the local chart, with δ chosen before N.
example (hm : MonotoneOn ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀)) (hR : R ∈ Ioc 0 r₀)
    (hf : ContDiff ℝ 3 η) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ N : ℕ, ∀ z : ℝ × ℝ,
        let B := fun w : ℝ × ℝ => laplacian (potential ω η R N) w.1 w.2 / 4
        |δ * B z| ≤ 1 / 2 ∧ |Real.log (1 + δ * B z)| ≤ 1 ∧
        ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
          |Real.log (1 + δ * B z) - Real.log (1 + δ * B w)| ≤ ω (dist z w)) ∧
      ∀ c : ℕ → ℝ, Tendsto
        (fun N : ℕ => deriv (deriv (fun t => δ * potential ω η R N t 0 - c N)) 0)
        atTop atTop :=
  local_non_dini hm hc hz hd hR hf hη hzero
