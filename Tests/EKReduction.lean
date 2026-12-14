module
import MAKH

open Matrix Set Metric MAKH MAKH.Frozen
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "V" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ↔ SmoothDirichlet d l L :=
  dirichlet_iff_smooth hl hL

example (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ↔ ClassicalInteriorApprox e l L l L :=
  dirichlet_iff_approx hl hL

example (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      (SmoothDirichlet d l L →
      ∀ F : Matrix d d ℝ → ℝ, UnitOperator l L F →
      ∀ u : V → ℝ, ContinuousOn u (closedBall 0 1) →
        Perron.IsSubsolution e F u → Perron.IsSupersolution e F u →
        (∀ y ∈ closedBall (0:V) 1, |u y| ≤ 1) →
        (∀ x ∈ ball (0:V) 1, ContDiffAt ℝ 2 u x ∧ F (hessian e u x) = 0) ∧
        (∀ x ∈ ball (0:V) (1/2), ‖Jet.d2 u x‖ ≤ D ∧ ∀ y ∈ ball (0:V) (1/2),
          ‖Jet.d2 u x - Jet.d2 u y‖ ≤ D * ‖x-y‖^ν)) :=
  viscosity_ek_of_smooth hl hL
