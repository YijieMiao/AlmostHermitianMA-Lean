module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {D : ℝ} (hek : EKOnUnit e l L D ν) (hG : UnitOperator l L G)
    {w : E → ℝ} (hb : ∀ y ∈ closedBall (0:E) 1, |w y| ≤ 1)
    (hw : ∀ p ∈ ball (0:E) 1, ContDiffAt ℝ 2 w p ∧ G (hessian e w p) = 0)
    (z : E) (hz : z ∈ ball (0:E) (1/2)) :
    ‖Jet.d2 w z‖ ≤ 4*D ∧
      ∀ y : E, ‖y-z‖ < 1/4 → ‖Jet.d2 w y - Jet.d2 w z‖ ≤ 4*D*(2:ℝ)^ν*‖y-z‖^ν :=
  ek_recenter hek hG hb hw z hz

example (hl : 0 < l) (hL : l ≤ L) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧
      ∀ F : Matrix d d ℝ → ℝ, UnitOperator l L F →
      ∀ w : E → ℝ, (∀ y ∈ closedBall (0:E) 1, |w y| ≤ 1) →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 w x ∧ F (hessian e w x) = 0) →
        ∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 w y‖ ≤ D ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 w y - Jet.d2 w z‖ ≤ D * ‖y-z‖^α :=
  classical_ek_interior hl hL
