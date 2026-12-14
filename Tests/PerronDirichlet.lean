module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

variable (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))

include hl hell in
example (hc : Continuous G) (hu : Candidate e G g u) (hx : x ∈ ball (0:V) 1)
    (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMin (u-q) x) (hpos : 0 < G (hessian e q x)) :
    ∃ f, Candidate e G g f ∧ (∀ y, u y ≤ f y) ∧ u x < f x :=
  lift_candidate e hc hl hell hu hx hq hm hpos

-- Continuous data need only be prescribed on the sphere. Every upper and
-- lower test uses the actual second Fréchet derivative on the unit ball.
include hl hell hz hg in
example (hG : Continuous G) (hconc : ConcaveOn ℝ univ G) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → g y = v y) ∧
      (∀ x ∈ ball (0:V) 1, ∀ q : V → ℝ, ContDiffAt ℝ 2 q x → IsLocalMax (v-q) x →
        0 ≤ G (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ q) x (e i) (e j))) ∧
      (∀ x ∈ ball (0:V) 1, ∀ q : V → ℝ, ContDiffAt ℝ 2 q x → IsLocalMin (v-q) x →
        G (Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ q) x (e i) (e j)) ≤ 0) :=
  Perron.dirichlet e G g hG hconc hz hl hell hg
