module

import MAKH

open MAKH MAKH.Sharp MAKH.Frozen Matrix Set Metric
open scoped NNReal Matrix.Norms.L2Operator
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : V} {r C : ℝ} {u : V → ℝ} {K H : ℝ≥0}

example {B : V → Z} {L : V → (V →L[ℝ] ℝ) →L[ℝ] Z}
    (hc : 0 ≤ C) (hb : Controlled B (closedBall p r) C)
    (hl : Controlled L (closedBall p r) C)
    (hu : ∀ z ∈ closedBall p r, ContDiffAt ℝ 3 u z)
    (hk : ∀ z ∈ closedBall p r, ‖fderiv ℝ u z‖ ≤ K)
    (hh : ∀ z ∈ closedBall p r, ‖Jet.d2 u z‖ ≤ H) :
    Controlled (fun z ↦ B z + L z (fderiv ℝ u z)) (closedBall p r)
      (C + C*K + C*H) :=
  controlled_affine hc hb hl hu hk hh

example {f : V → Z} {α : ℝ≥0} (hc : 0 ≤ C)
    (hf : Controlled f (closedBall p r) C) (hr : 2*r ≤ 1) (hα : α ≤ 1) :
    ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r, ‖f x - f y‖ ≤ C * dist x y ^ (α:ℝ) :=
  controlled_power hc hf hr hα

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

example {A : Matrix ι ι ℂ} {P : Matrix d d ℝ →L[ℝ] Matrix ι ι ℂ}
    {u : Space d → ℝ} {z : Space d} {C H : ℝ}
    (hc : 0 ≤ C) (ha : ‖A‖ ≤ C) (hp : ‖P‖ ≤ C) (hh : ‖Jet.d2 u z‖ ≤ H) :
    (A + P (N u z)).trace.re ≤ Fintype.card ι * (C + C * (coordCost d * H)) :=
  trace_from_jet hc ha hp hh
