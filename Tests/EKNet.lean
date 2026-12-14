module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → V), 0 < N ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ {F : Matrix d d ℝ → ℝ}, UnitOperator l L F →
      ∀ {P : Matrix d d ℝ} {D : V →L[ℝ] V →L[ℝ] ℝ}, (∀ x y, D x y = D y x) →
      F (P + coeff e D) = F P →
      ∀ b : ℝ, 0 ≤ b → (∀ i, D (v i) (v i) ≤ b) →
      ‖D‖ ≤ 2 * (Fintype.card d * L / l) * b :=
  finite_level_directions e hl hL

local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → E) (A : ℝ), 0 < N ∧ 0 < A ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ {F : Matrix d d ℝ → ℝ}, UnitOperator l L F →
    ∀ {w : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 w x ∧ F (hessian e w x) = 0) →
    ∀ y ∈ ball (0:E) 1, ∀ z ∈ ball (0:E) 1, ∀ b : ℝ, 0 ≤ b →
      (∀ i, Jet.d2 w y (v i) (v i) - Jet.d2 w z (v i) (v i) ≤ b) →
      ‖Jet.d2 w y - Jet.d2 w z‖ ≤ A*b :=
  finite_directions hl hL
