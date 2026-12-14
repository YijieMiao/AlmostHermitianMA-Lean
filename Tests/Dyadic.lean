module

import MAKH

open Set MeasureTheory Filter

-- MA §4.1, §5. Only values at positive radii enter.
example (ω : ℝ → ℝ) (R q : ℝ) (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (hnn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t)
    (hd : IntegrableOn (fun t => ω t / t) (Ioc 0 R)) :
    Summable (fun i : ℕ => ω (R * q ^ i)) ∧
      (∑' i : ℕ, ω (R * q ^ i)) ≤ ω R + (∫ t in Ioc 0 R, ω t / t) / |Real.log q| :=
  MAKH.dini_geometric_sum hR hq h1 hm hnn hd

example (ω : ℝ → ℝ) (R q : ℝ) (hR : 0 < R) (hq : 0 < q) (h1 : q < 1)
    (hm : MonotoneOn ω (Ioc 0 R)) (hnn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) :
    (IntegrableOn (fun t => ω t / t) (Ioc 0 R) ↔ Summable (fun i : ℕ => ω (R * q ^ i))) :=
  MAKH.dini_iff_summable_geometric hR hq h1 hm hnn

example (ω : ℝ → ℝ) (r₀ R : ℝ) (hR : 0 < R) (hle : R ≤ r₀)
    (hm : MonotoneOn ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ ω t)
    (hd : ¬ IntegrableOn (fun t => ω t / t) (Ioc 0 r₀)) :
    Tendsto (fun N : ℕ => 2 * ∑ i ∈ Finset.range (N + 1), ω (R * (1 / 2) ^ i)) atTop atTop :=
  MAKH.tendsto_twice_dyadic_sum_of_not_dini hR hle hm hnn hd

example (ω : ℝ → ℝ) (R a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (hm : MonotoneOn ω (Ioc 0 R)) :
    ω a * Real.log (b / a) ≤ (∫ t in Ioc a b, ω t / t) ∧
      (∫ t in Ioc a b, ω t / t) ≤ ω b * Real.log (b / a) :=
  MAKH.dini_annulus ha hab hb hm

-- MA §5, L2200. The distance may be zero, including coincident points.
example (ω : ℝ → ℝ) (r₀ r d : ℝ) (hm : MonotoneOn ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hr : r ∈ Ioc 0 r₀) (hd : d ∈ Icc 0 r₀) :
    ω r * min 1 (d / r) ≤ ω d :=
  MAKH.concave_scale_min hm hc hz hr hd

-- MA §5, L2195–2203. Taking q = 1/2 and S = range (N+1) gives the manuscript sum.
example (X : Type*) [PseudoMetricSpace X] (ω : ℝ → ℝ) (r₀ R q C : ℝ)
    (hm : MonotoneOn ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hR : R ∈ Ioc 0 r₀) (hq : 0 < q) (h1 : q < 1) (ρ : X → ℝ) (β : ℕ → X → ℝ)
    (hsupp : ∀ i x, β i x ≠ 0 → ρ x ∈ Ioc (R * q ^ (i+1)) (R * q ^ i))
    (hb : ∀ i x, |β i x| ≤ C)
    (hl : ∀ i x y, |β i x - β i y| ≤ C * (dist x y / (R * q ^ i)))
    (S : Finset ℕ) (x y : X) (hd : dist x y ≤ r₀) :
    |∑ i ∈ S, ω (R * q ^ i) * β i x| ≤ C * ω R ∧
      |(∑ i ∈ S, ω (R * q ^ i) * β i x) - (∑ i ∈ S, ω (R * q ^ i) * β i y)| ≤
        4 * C * ω (dist x y) :=
  MAKH.annular_modulus hm hc hz hR hq h1 ρ β hsupp hb hl S x y hd

-- MA §5, L2207–2212. The same positive δ works for every finite sum.
example (ω : ℝ → ℝ) (r₀ R q C : ℝ)
    (hm : MonotoneOn ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) ω) (hz : ω 0 = 0)
    (hR : R ∈ Ioc 0 r₀) (hq : 0 < q) (h1 : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (β : ℕ → X → ℝ),
      (∀ i x, β i x ≠ 0 → ρ x ∈ Ioc (R * q ^ (i+1)) (R * q ^ i)) →
      (∀ i x, |β i x| ≤ C) →
      (∀ i x y, |β i x - β i y| ≤ C * (dist x y / (R * q ^ i))) →
      ∀ (S : Finset ℕ) (x : X),
      let B := fun z => ∑ i ∈ S, ω (R * q ^ i) * β i z
      |δ * B x| ≤ 1/2 ∧ |Real.log (1 + δ * B x)| ≤ 1 ∧
        ∀ y : X, dist x y ≤ r₀ →
          |Real.log (1 + δ * B x) - Real.log (1 + δ * B y)| ≤ ω (dist x y) :=
  MAKH.exists_delta_annular_log_modulus C hm hc hz hR hq h1
