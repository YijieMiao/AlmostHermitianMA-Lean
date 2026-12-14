module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L)
    (hG : UnitOperator l L G) {P : Matrix d d ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hs : ∀ v w, A v w = A w v)
    (hle : G (P + coeff e A) = G P) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : V, ‖v‖ = 1 → A v v ≤ b) :
    ‖A‖ ≤ (Fintype.card d * L / l) * b :=
  same_level_bound e hl hL hG hs hle hb h

example {A : V →L[ℝ] V →L[ℝ] ℝ} (e : OrthonormalBasis d ℝ V) (hp : ∀ v, 0 ≤ A v v)
    (w : V) (hw : ‖w‖ = 1) : A w w ≤ ∑ i, A (e i) (e i) :=
  coeff_trace_bound e hp w hw
