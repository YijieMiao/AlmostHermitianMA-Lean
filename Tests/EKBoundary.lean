module
import MAKH

open Matrix Set Metric MAKH MAKH.Frozen
open scoped ContDiff Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "V" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example (hl : 0 < l) :
    DirichletOnUnit e l L ↔
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ u : V → ℝ, ContinuousOn u (closedBall 0 1) →
      Perron.IsSubsolution e G u → Perron.IsSupersolution e G u →
      ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 u z :=
  dirichlet_iff_regular hl

example : SmoothDirichlet d l L ↔
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G → ContDiff ℝ ∞ G →
    ∀ w : V → ℝ, ContDiff ℝ ∞ w →
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = v y) ∧
      ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0 :=
  Iff.rfl
