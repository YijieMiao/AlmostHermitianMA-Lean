module

import MAKH

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d

example {N : ℕ} (hN : 0 < N) {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (x : E) (R ε : ℝ), 0 < R → 0 < ε →
      ∀ (w : Fin N → ℕ → E → ℝ) (P : E → (Fin N → ℝ) → Prop),
      (∀ i n, eLpNorm (w i n) (ENNReal.ofReal p)
          (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
          ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p) * ε)) →
      (∀ i n, ContinuousOn (w i n) (ball x R)) →
      (∀ᵐ z ∂volume, z ∈ ball x R → ∃ a : Fin N → ℝ, P z a ∧
        ∀ i, Tendsto (fun n => w i n z) atTop (𝓝 (a i))) →
      ∃ z ∈ ball x R, ∃ a : Fin N → ℝ, P z a ∧ ∀ i, a i ≤ D*ε :=
  MAKH.Regularize.common_limit (d:=d) hN hp hC
