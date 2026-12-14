module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

open MAKH.Perron.Oscillation

example {δ D : ℝ} (hu : ∀ z h : V, ‖z‖ ≤ 10*τ → ‖h‖ ≤ 2*τ →
    4*diff u z h - diff u z (h+h) ≤ δ) (hD : Diagonal u (2*τ) D) :
    Diagonal u τ (D/8 + 3*δ/2) :=
  Gap.improve hu hD

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) {ρ C : ℝ}
    (hρ : 1/8 < ρ) (hρ' : ρ < 1/4) (hC : 0 ≤ C)
    (hg : ∀ F : Matrix d d ℝ → ℝ, UnitOperator l L F →
      ∀ w : V → ℝ, ContinuousOn w (ball 0 1) →
      IsSubsolution e F w → IsSupersolution e F w → SmoothApprox e F w →
      (∀ y ∈ ball (0:V) 1, |w y| ≤ 1) →
      ∀ j : ℕ, let r := (1/16:ℝ)*(1/2)^j; ∀ z h : V, ‖z‖ ≤ 10*r → ‖h‖ ≤ 2*r → 4*diff w z h - diff w z (h+h) ≤ C*ρ^j) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  pde_of_gap e hl hρ hρ' hC hg
