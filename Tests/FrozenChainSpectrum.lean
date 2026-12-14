module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example {l L : ℝ} (hl : l ≤ L) {H : Matrix d d ℝ} (hh : H.IsHermitian) :
    PucciUpper l L H ↔ ∃ A : Matrix d d ℝ, l • (1 : Matrix d d ℝ) ≤ A ∧
      A ≤ L • (1 : Matrix d d ℝ) ∧ 0 ≤ (A * H).trace :=
  pucciUpper_iff hl hh
