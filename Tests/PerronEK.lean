module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν)
    (hf : Flatness e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  pde_of_flatness e hl hτ ht hν hf
