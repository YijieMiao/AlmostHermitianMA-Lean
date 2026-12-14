module
import MAKH
import Mathlib.Util.AssertNoSorry

open Matrix Set Metric MAKH MAKH.Frozen
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

-- Uniform parameters before the operator and the classical solution.
example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ u : E → ℝ, (∀ x ∈ closedBall (0:E) 1, |u x| ≤ 1) →
      (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ‖Jet.d2 u 0‖ ≤ D ∧
      ∀ x ∈ ball (0:E) (1/2), ‖Jet.d2 u x - Jet.d2 u 0‖ ≤ D * ‖x‖^ν :=
  classical_ek (d:=d) hl hL

assert_no_sorry MAKH.Frozen.classical_ek
#print axioms MAKH.Frozen.classical_ek
