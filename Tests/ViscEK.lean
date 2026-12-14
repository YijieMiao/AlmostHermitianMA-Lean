module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Perron MAKH.Frozen Matrix Metric Set
open scoped Matrix.Norms.L2Operator ContDiff

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

-- The old smooth-data target, fully expanded. No solution, regularity
-- theory, or approximation sequence appears as a hypothesis.
example (hl : 0 < l) (hL : l ≤ L)
    (G : Matrix d d ℝ → ℝ) (hG : UnitOperator l L G) (hg : ContDiff ℝ ∞ G)
    (w : E → ℝ) (hw : ContDiff ℝ ∞ w) :
    ∃ v : E → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = v y) ∧
      (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) :=
  smooth_dirichlet hl hL G hG hg w hw

example (hl : 0 < l) (hL : l ≤ L)
    (G : Matrix d d ℝ → ℝ) (h0 : G 0 = 0) (hc : Continuous G)
    (hg : ConcaveOn ℝ univ G)
    (he : ∀ Q N : Matrix d d ℝ, N.PosSemidef →
      l * N.trace ≤ G (Q + N) - G Q ∧ G (Q + N) - G Q ≤ L * N.trace)
    (w : E → ℝ) (hw : ContinuousOn w (sphere 0 1)) :
    ∃ v : E → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = v y) ∧
      (∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) :=
  continuous_boundary hl hL G ⟨h0,hc,hg,he⟩ w hw

-- Tests at interior points, with no a priori bounds.
example (hl : 0 < l) (hL : l ≤ L)
    (G : Matrix d d ℝ → ℝ) (hG : UnitOperator l L G)
    (u : E → ℝ) (hc : ContinuousOn u (ball 0 1))
    (hs : ∀ x ∈ ball (0:E) 1, ∀ q : E → ℝ, ContDiffAt ℝ 2 q x →
      IsLocalMax (u-q) x → 0 ≤ G (hessian e q x))
    (ht : ∀ x ∈ ball (0:E) 1, ∀ q : E → ℝ, ContDiffAt ℝ 2 q x →
      IsLocalMin (u-q) x → G (hessian e q x) ≤ 0) :
    ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0 :=
  viscosity_interior hl hL hG hc hs ht

example (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : E → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ closedBall (0:E) 1, |u y| ≤ a) →
        ContinuousOn u (ball 0 1) → IsSubsolution e G u → IsSupersolution e G u →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) ∧
        ∀ y ∈ ball (0:E) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν :=
  viscosity_ek_full hl hL

example (hl : 0 < l) (hL : l ≤ L) : DirichletOnUnit e l L :=
  dirichlet_unit hl hL

example (l L : ℝ) (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ∧ ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν :=
  frozen_pde l L hl hL

assert_no_sorry MAKH.Frozen.viscosity_interior
assert_no_sorry MAKH.Frozen.continuous_boundary
assert_no_sorry MAKH.Frozen.viscosity_ek_full
assert_no_sorry MAKH.Frozen.smooth_dirichlet
assert_no_sorry MAKH.Frozen.dirichlet_unit
assert_no_sorry MAKH.Frozen.frozen_pde
#print axioms MAKH.Frozen.viscosity_interior
#print axioms MAKH.Frozen.continuous_boundary
#print axioms MAKH.Frozen.viscosity_ek_full
#print axioms MAKH.Frozen.smooth_dirichlet
#print axioms MAKH.Frozen.dirichlet_unit
#print axioms MAKH.Frozen.frozen_pde
