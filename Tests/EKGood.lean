module

import MAKH

open MeasureTheory Matrix Set Metric TauCeti.PDE MAKH MAKH.Frozen
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace ENNReal

example {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p T : ℝ} (hp : 0 < p) (hT : 0 ≤ T) (w : X → ℝ)
    (h : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal T) :
    Integrable (fun z ↦ ‖w z‖ ^ p) μ ∧ (∫ z, ‖w z‖ ^ p ∂μ) ≤ T ^ p :=
  deficit_integral hp hT h

example {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    {p C R V b : ℝ} {m : ℕ} {A : Set X}
    (hp : 0 < p) (hC : 0 < C) (hR : 0 < R) (hV : 0 < V) (hb : 0 ≤ b)
    (hA : μ.real A = V * R^m) (w : ι → X → ℝ)
    (h : ∀ i, eLpNorm (w i) (ENNReal.ofReal p) (μ.restrict A) ≤
      ENNReal.ofReal (C * R ^ ((m : ℝ) / p) * b)) :
    ∃ z ∈ A, ∀ i, w i z ≤ ((Fintype.card ι : ℝ) * C^p / V) ^ p⁻¹ * b :=
  simultaneous_deficits hp hC hR hV hb hA w h

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) {N : ℕ} (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ∀ (v : Fin N → E), (∀ i, ‖v i‖ = 1) →
      ∀ (x : E) (R S : ℝ), 0 < R → R < S → closedBall x S ⊆ ball 0 1 →
      ∀ (M : Fin N → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → Jet.d2 u y (v i) (v i) ≤ M i) →
      (∀ i, ∃ y ∈ ball x (R/4), M i - Jet.d2 u y (v i) (v i) ≤ B) →
      ∃ z ∈ ball x (R/(16*√(Fintype.card d))),
        ∀ i, M i - Jet.d2 u z (v i) (v i) ≤ K*B :=
  directional_good_point_inner (d := d) hl hL hN

example {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) {N : ℕ} (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ∀ (v : Fin N → E), (∀ i, ‖v i‖ = 1) →
      ∀ (x : E) (R : ℝ), 0 < R → closedBall x (2*R) ⊆ ball 0 1 →
      ∀ (M : Fin N → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → Jet.d2 u y (v i) (v i) ≤ M i) →
      (∀ i, ∃ y ∈ closedBall x (R/8), M i - Jet.d2 u y (v i) (v i) ≤ B) →
      ∃ z ∈ closedBall x R, ∀ i, M i - Jet.d2 u z (v i) (v i) ≤ K*B :=
  directional_good_point (d := d) hl hL hN
