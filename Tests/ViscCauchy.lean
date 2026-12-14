module

import MAKH

open MAKH Filter Topology Set Metric

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {f : ℕ → E → ℝ} {u : E → ℝ} (ho : IsOpen U)
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (f n) x)
    (hpt : ∀ x, x ∈ U → Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖Jet.d2 (f m) y - Jet.d2 (f n) y‖ ≤ ε) :
    ∀ x ∈ U, ContDiffAt ℝ 2 u x :=
  contDiffAt_of_hess_cauchy ho hf hpt hc

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {f : ℕ → E → ℝ} {u : E → ℝ} (ho : IsOpen U)
    (hf : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (f n) x)
    (hpt : ∀ x, x ∈ U → Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hc : ∀ x ∈ U, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
      ∀ y ∈ ball x r, ∀ m ≥ N, ∀ n ≥ N, ‖Jet.d2 (f m) y - Jet.d2 (f n) y‖ ≤ ε) :
    ∃ (p : E → E →L[ℝ] ℝ) (q : E → E →L[ℝ] E →L[ℝ] ℝ),
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n)) p atTop U ∧
      TendstoLocallyUniformlyOn (fun n => Jet.d2 (f n)) q atTop U :=
  Jet.jet_limits_of_cauchy ho hf hpt hc
