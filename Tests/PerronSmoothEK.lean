module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hτ : 0 < τ) (ht : τ < 1/4)
    (hν : 0 < ν)
    (hf : ∀ F : Matrix d d ℝ → ℝ, UnitOperator l L F →
      ∀ w : V → ℝ, ContinuousOn w (ball 0 1) →
        IsSubsolution e F w → IsSupersolution e F w → SmoothApprox e F w →
        (∀ y ∈ ball (0:V) 1, |w y| ≤ 1) →
        ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
          (∀ v w, A v w = A w v) ∧ ∀ y ∈ closedBall (0:V) τ,
            |w y - Jet.poly 0 c M A y| ≤ τ^ν / 4 * τ^2) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  MAKH.Perron.Smooth.pde_of_flatness e hl hτ ht hν hf
