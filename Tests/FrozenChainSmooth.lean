module

import MAKH

open Matrix Metric Set Filter Topology MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d ι V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

example (e : d → V) (G : Matrix d d ℝ → ℝ) (u : V → ℝ) :
    SmoothApprox e G u ↔
    ∀ K : Set V, K ⊆ ball (0:V) 1 → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ w : V → ℝ, ∀ x ∈ K, ContDiffAt ℝ 2 w x ∧ 0 ≤ G (hessian e w x) ∧ |w x - u x| < ε :=
  Iff.rfl
