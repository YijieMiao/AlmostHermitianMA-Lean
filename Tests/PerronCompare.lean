module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

variable (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))

include hl hell hz in
example (hc : ContinuousOn u (closedBall 0 1)) (hu : IsSubsolution e G u)
    (hv : IsSupersolution e G u) {a : ℝ} (hb : ∀ y, ‖y‖ = 1 → |u y| ≤ a)
    (x : V) (hx : x ∈ closedBall (0:V) 1) : |u x| ≤ a :=
  Perron.amplitude e hl hell hz hc hu hv hb x hx

include hl hell in
example (hv : ContinuousOn v (closedBall 0 1)) (hs : IsSubsolution e G v)
    (ht : IsSupersolution e G v)
    (hu : ContinuousOn u (closedBall 0 1)) (hdu : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 u z)
    (hb : ∀ y, ‖y‖ = 1 → u y = v y)
    {C μ : ℝ} (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (hr : ∀ z ∈ ball (0:V) 1, |G (hessian e u z)| ≤ μ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |u x - v x| ≤ C*μ*(1-‖x‖^2) ∧ |u x - v x| ≤ C*μ :=
  compare_residual e hl hell hv hs ht hu hdu hb hc hr x hx
