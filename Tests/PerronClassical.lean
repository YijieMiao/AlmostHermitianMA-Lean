module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example {e : d → V} (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hx : x ∈ ball (0:V) 1) (hu : ContDiffAt ℝ 2 u x) :
    G (hessian e u x) = 0 := equation_at hs ht hx hu

example {e : d → V} (hl : 0 < l) (hG : UnitOperator l L G)
    (hu : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 u y ∧ G (hessian e u y) = 0) :
    ContinuousOn u (ball 0 1) ∧ IsSubsolution e G u ∧ IsSupersolution e G u :=
  viscosity_of_classical hl hG hu

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hG : UnitOperator l L G) (hc : ContinuousOn g (closedBall 0 1))
    (hg : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 g y)
    {a C μ : ℝ} (ha : ∀ y, ‖y‖ = 1 → |g y| ≤ a)
    (hC : 1 ≤ 2 * Fintype.card d * l * C)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e g y)| ≤ μ) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → g y = v y) ∧ IsSubsolution e G v ∧ IsSupersolution e G v ∧
      ∀ y ∈ closedBall (0:V) 1, |v y| ≤ a ∧
        |g y - v y| ≤ C*μ*(1-‖y‖^2) ∧ |g y - v y| ≤ C*μ :=
  comparison_exists e hl hG hc hg ha hC hr
