module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hb : ∀ y ∈ closedBall (0:V) 1, |u y| ≤ a)
    (hu : ∀ y ∈ ball (0:V) (1/2), ContDiffAt ℝ 2 u y)
    (hh : ∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 u y‖ ≤ M)
    (hx : x ∈ ball (0:V) (1/2)) :
    ‖fderiv ℝ u x‖ ≤ 8*a + M :=
  interior_gradient ha hM hb hu hh x hx

example (hl : 0 < l) (hL : l ≤ L) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧
      ∀ F : Matrix d d ℝ → ℝ, UnitOperator l L F →
      ∀ (w : E → ℝ) (b : ℝ), 0 ≤ b → (∀ y ∈ closedBall (0:E) 1, |w y| ≤ b) →
        (∀ p ∈ ball (0:E) 1, ContDiffAt ℝ 2 w p ∧ F (hessian e w p) = 0) →
        ∀ y ∈ ball (0:E) (1/2), |w y| ≤ D*b ∧ ‖fderiv ℝ w y‖ ≤ D*b ∧
          ‖Jet.d2 w y‖ ≤ D*b ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 w y - Jet.d2 w z‖ ≤ D*b * ‖y-z‖^α :=
  classical_ek_full hl hL
