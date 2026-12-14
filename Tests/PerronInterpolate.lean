module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

open MAKH.Perron.Oscillation

example (e : OrthonormalBasis d ℝ V) (hτ : 0 < τ) {δ : ℝ}
    (ho : ∀ y, u (-y) = -u y)
    (hc : ContinuousOn u (closedBall 0 τ))
    (hd : ∀ y h : V, ‖y‖ ≤ τ → ‖h‖ ≤ τ → |u (y+h) + u (y-h) - 2*u y| ≤ δ)
    (hx : ‖x‖ ≤ τ) :
    |u x - interp e τ u x| ≤ 3 * Fintype.card d * δ :=
  AlmostLinear.approx e hτ ⟨ho,hc,hd⟩ hx
