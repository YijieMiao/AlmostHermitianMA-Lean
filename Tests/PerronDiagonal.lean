module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

open MAKH.Perron.Oscillation

example {δ : ℝ} (hu : ∀ z h : V, ‖z‖ ≤ 4*τ → ‖h‖ ≤ 2*τ →
    diff u (z+h) h - diff u z h ≤ δ) (hτ : 0 < τ) :
    ∀ y z h : V, ‖y‖ ≤ 2*τ → ‖z‖ ≤ 2*τ → ‖h‖ ≤ τ →
      |diff u y h - diff u z h| ≤ 8*δ :=
  Diagonal.variation hu hτ

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) (h : SmallDiagonal e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  pde_of_diagonal e hl hτ ht hν h
