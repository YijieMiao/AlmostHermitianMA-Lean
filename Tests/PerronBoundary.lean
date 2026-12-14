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

example {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, ‖p‖ = 1 → ∀ x ∈ closedBall (0:V) 1,
      |envelope e G g x - g p| ≤ ε + C * ‖x-p‖ :=
  boundary_control hl hell hz hg e hε

example (p : V) (hp : ‖p‖ = 1) : g p = envelope e G g p :=
  envelope_boundary hl hell hz hg e p hp
