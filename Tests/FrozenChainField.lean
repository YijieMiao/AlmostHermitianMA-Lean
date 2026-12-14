module

import MAKH

open Matrix Set Metric Filter Topology TauCeti.PDE MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {W : Set E} {u : E → ℝ} (hu : ∀ x ∈ W, ContDiffAt ℝ 2 u x)
    (hp : ∀ x ∈ W, PucciUpper l L (-hessian e u x)) :
    ∃ a : E → Matrix d d ℝ, UniformlyEllipticOn W a l L ∧
      ∀ x ∈ W, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
  classical_pucci_field hl hL hu hp

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {u : E → ℝ} (hu : ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0)
    (h : E) {b : ℝ} (hb : 0 < b) (M : ℝ) {x : E} {R : ℝ}
    (hi : ∀ y ∈ closedBall x R, y ∈ ball (0:E) 1 ∧ y+h ∈ ball (0:E) 1 ∧ y-h ∈ ball (0:E) 1)
    (hm : ∀ y ∈ closedBall x R, b*(u (y+h)+u (y-h)-2*u y) ≤ M) :
    let w := fun y => M - b*(u (y+h)+u (y-h)-2*u y)
    ContinuousOn w (closedBall x R) ∧ ContDiffOn ℝ 2 w (ball x R) ∧
    (∀ y ∈ closedBall x R, 0 ≤ w y) ∧
    ∃ a : E → Matrix d d ℝ, UniformlyEllipticOn (ball x R) a l L ∧
      ∀ y ∈ ball x R, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ w) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
  classical_second_field hl hL hG hu h hb M hi hm
