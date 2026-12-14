module

import MAKH

open Matrix Set MAKH.Frozen
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hu : UniformContinuous f) (hc : ConcaveOn ℝ univ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ConcaveOn ℝ univ g ∧
      (∀ x, |g x - f x| ≤ ε) ∧
      ∀ x y : E, ∀ a : ℝ, (∀ z, a ≤ f (x-z) - f (y-z)) → a ≤ g x - g y :=
  smooth_concave_average hu hc hε

example {d : Type*} [Fintype d] [DecidableEq d] {l L : ℝ} {G : Matrix d d ℝ → ℝ}
    (hG : UnitOperator l L G) (hu : UniformContinuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ ContDiff ℝ ∞ H ∧
      ∀ Q : Matrix d d ℝ, |H Q - G Q| ≤ ε :=
  smooth_unit_uniform hG hu hε
