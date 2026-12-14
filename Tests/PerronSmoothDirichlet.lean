module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hG : UnitOperator l L G)
    (hg : ContinuousOn g (sphere 0 1)) :
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → g y = v y) ∧ IsSubsolution e G v ∧ IsSupersolution e G v ∧
      (∀ K : Set V, K ⊆ ball (0:V) 1 → IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ w : V → ℝ, ∀ x ∈ K, ContDiffAt ℝ 2 w x ∧ 0 ≤ G (hessian e w x) ∧
          |w x - v x| < ε) :=
  MAKH.Perron.Smooth.dirichlet hl (fun P N h ↦ (hG.2.2.2 P N h).1) hG.2.2.1 hG.1 hg e hG.2.1
