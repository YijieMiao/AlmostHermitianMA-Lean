module
import MAKH
import Mathlib.Util.AssertNoSorry

open Matrix Set Metric MAKH MAKH.Frozen MAKH.Regularize MeasureTheory
open scoped ENNReal

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {f : E → ℝ} {x : E} {R S M : ℝ}, R < S → ContinuousOn f (closedBall x S) →
    (∀ y ∈ closedBall x S, f y ≤ M) →
    (∀ y ∈ ball x S, ∀ q : E → ℝ, ContDiffAt ℝ 2 q y →
        IsLocalMax (f-q) y → PucciUpper l L (hessian e q y)) →
    ∀ y ∈ ball x (R / 4),
      eLpNorm (fun z => M - f z) (ENNReal.ofReal p)
        (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (M - f y) :=
  MAKH.Regularize.weak_harnack (d:=d) hl hL

assert_no_sorry MAKH.Regularize.weak_harnack
#print axioms MAKH.Regularize.weak_harnack
