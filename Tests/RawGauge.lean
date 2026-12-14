module

import MAKH

open Filter Topology Set MeasureTheory MAKH

example {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hm : MonotoneOn ρ (Ioc 0 R))
    (hl : ∀ t ∈ Ioc 0 R, √t ≤ ρ t) (hi : IntegrableOn (fun t ↦ ρ t / t) (Ioc 0 R)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, r i ∈ Ioc 0 R ∧ r i ≤ (1/2 : ℝ)^(i+1) ∧
        (∫ t in Ioc 0 R, min (ρ t) (ρ (r i)) / t) ≤ (1/2 : ℝ)^(i+1)) ∧
      (∀ t ∈ Ioc 0 R, Summable (fun i ↦ min (ρ t) (ρ (r i)))) ∧
      MonotoneOn (rawGauge ρ r) (Ioc 0 R) ∧
      IntegrableOn (fun t ↦ rawGauge ρ r t / t) (Ioc 0 R) ∧
      (∫ t in Ioc 0 R, rawGauge ρ r t / t) ≤ 1 ∧
      Tendsto (rawGauge ρ r) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t ↦ rawGauge ρ r t / ρ t) (𝓝[>] 0) atTop :=
  rawGauge_exists hR hm hl hi

example {ρ : ℝ → ℝ} {R : ℝ} {r : ℕ → ℝ} (hm : MonotoneOn ρ (Ioc 0 R))
    (hr : Antitone r) (hr' : ∀ i, r i ∈ Ioc 0 R) (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioc 0 R) (htN : t ≤ r (N - 1)) :
    ∑ i ∈ Finset.range N, min (ρ t) (ρ (r i)) = (N : ℝ) * ρ t :=
  rawGauge_prefix hm hr hr' N ht htN
