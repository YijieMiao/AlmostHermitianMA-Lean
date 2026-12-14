module

import MAKH

open Matrix MAKH.Frozen
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder

example {d : Type*} [Fintype d] [DecidableEq d] {l L : ℝ}
    (hl : 0 < l) (hL : l ≤ L) {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ ContDiff ℝ ∞ H ∧
      ∀ Q : Matrix d d ℝ, Q.IsHermitian → |H Q - G Q| ≤ ε :=
  smooth_unit_approx hl hL hG hε
