module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

variable (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hz : G 0 = 0) (hg : ContinuousOn g (sphere 0 1))

include hl hell hz hg

example (hconc : ConcaveOn ℝ univ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ a : V, ‖a‖ ≤ 1-t →
      ∀ x ∈ closedBall (0:V) 1, envelope e G g (a + t • x) ≤ envelope e G g x + ε :=
  envelope_contract hl hell hz hg hconc e hε

example (hconc : ConcaveOn ℝ univ G) :
    ContinuousOn (envelope e G g) (closedBall 0 1) :=
  envelope_continuous hl hell hz hg hconc e
