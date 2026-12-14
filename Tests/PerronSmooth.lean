module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hG : UnitOperator l L G)
    (hg : ContinuousOn g (sphere 0 1)) :
    ContinuousOn (MAKH.Perron.Smooth.envelope e G g) (closedBall 0 1) ∧
    ∀ y, ‖y‖ = 1 → g y = MAKH.Perron.Smooth.envelope e G g y :=
  ⟨MAKH.Perron.Smooth.envelope_continuous hl (fun P N h ↦ (hG.2.2.2 P N h).1)
     hG.1 hg hG.2.2.1 e,
   MAKH.Perron.Smooth.envelope_boundary hl (fun P N h ↦ (hG.2.2.2 P N h).1) hG.1 hg e⟩
