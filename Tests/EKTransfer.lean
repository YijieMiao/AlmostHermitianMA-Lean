module
import MAKH

open Matrix Set Metric MAKH MAKH.Frozen
open scoped ContDiff
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L l' L' : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {w : E → ℝ} (h : ContinuousOn w (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ z, ‖z‖ = 1 → |w z - g z| ≤ ε :=
  smooth_boundary h hε

example (hl : 0 < l) (hl' : 0 < l') (hL' : l' ≤ L')
    (ha : ApproximateDirichlet e l L l' L') :
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ w : E → ℝ, ContinuousOn w (closedBall 0 1) →
    ∃ v : E → ℝ, ContinuousOn v (closedBall 0 1) ∧
    (∀ y, ‖y‖ = 1 → w y = v y) ∧
    (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) :=
  dirichlet_of_residual hl hl' hL' ha

example (hl : 0 < l) (hD : DirichletOnUnit e l L) {G : Matrix d d ℝ → ℝ}
    (hG : UnitOperator l L G) {v : E → ℝ} (hc : ContinuousOn v (closedBall 0 1))
    (hs : Perron.IsSubsolution e G v) (ht : Perron.IsSupersolution e G v) :
    ∀ z ∈ ball (0:E) 1, ContDiffAt ℝ 2 v z ∧ G (hessian e v z) = 0 :=
  regular_of_dirichlet hl hD hG hc hs ht
