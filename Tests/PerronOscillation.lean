module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

open MAKH.Perron.Oscillation

example (e : OrthonormalBasis d ℝ V) {δ : ℝ}
    (hu : ∀ y z h : V, ‖y‖ ≤ 2*τ → ‖z‖ ≤ 2*τ → ‖h‖ ≤ τ →
      |(u (y+h) + u (y-h) - 2 * u y) - (u (z+h) + u (z-h) - 2 * u z)| ≤ δ)
    (hτ : 0 < τ) (ht : τ < 1/4) (hδ : 0 ≤ δ) (hc : ContinuousOn u (ball 0 1)) :
    ∃ (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ closedBall (0:V) τ,
        |u y - Jet.poly 0 (u 0) M A y| ≤
          (1 + 5*(Fintype.card d : ℝ) + 2*(Fintype.card d : ℝ)^2) * δ :=
  Variation.quadratic e hu hτ ht hδ hc

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) (h : SmallOscillation e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  pde_of_oscillation e hl hτ ht hν h
