module

import MAKH

open MAKH.Perron MAKH.Frozen MAKH.Regularize

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}

example [FiniteDimensional ℝ V] (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) :
    ∃ (N : ℕ) (v : Fin N → V) (A : ℝ), 0 < N ∧ 0 < A ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ P Q : V →L[ℝ] V →L[ℝ] ℝ, (∀ x y, P x y = P y x) → (∀ x y, Q x y = Q y x) →
      G (coeff e P) = 0 → 0 ≤ G (coeff e Q) →
      ∀ b : ℝ, 0 ≤ b → (∀ i, Q (v i) (v i) - P (v i) (v i) ≤ b) →
      ‖Q - P‖ ≤ A*b :=
  higher_directions e hl hL
