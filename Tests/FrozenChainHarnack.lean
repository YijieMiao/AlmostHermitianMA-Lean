module

import MAKH

open MeasureTheory Matrix Set Metric Filter Topology TauCeti.PDE MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
    ∀ (h : E) {b : ℝ}, 0 < b → ∀ (M : ℝ) {x : E} {R : ℝ},
    (∀ y ∈ closedBall x R, y ∈ ball (0:E) 1 ∧ y+h ∈ ball (0:E) 1 ∧ y-h ∈ ball (0:E) 1) →
    (∀ y ∈ closedBall x R, b*(u (y+h)+u (y-h)-2*u y) ≤ M) →
    let w := fun y => M - b*(u (y+h)+u (y-h)-2*u y)
    ∀ y ∈ ball x (R / 4),
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (w y) :=
  second_weak_harnack (d := d) hl hL

omit [DecidableEq d] in
example {u : E → ℝ}
    (hu : ∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y)
    {x v : E} {R S : ℝ} (hrs : R < S) (hi : closedBall x S ⊆ ball (0:E) 1)
    (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ closedBall x R,
    (y ∈ ball (0:E) 1 ∧ y+t • v ∈ ball (0:E) 1 ∧ y-t • v ∈ ball (0:E) 1) ∧
    |(t^2)⁻¹*(u (y+t • v)+u (y-t • v)-2*u y) - Jet.d2 u y v v| ≤ ε :=
  uniform_directional_difference hu hrs hi hv hε

example [Nonempty d] {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
    ∀ {x v : E} {R S : ℝ}, R < S → closedBall x S ⊆ ball (0:E) 1 →
    ‖v‖ = 1 → ∀ M : ℝ, (∀ y ∈ closedBall x R, Jet.d2 u y v v ≤ M) →
    let w := fun y => M - Jet.d2 u y v v
    ∀ y ∈ ball x (R / 4),
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (w y) :=
  directional_weak_harnack (d := d) hl hL
