module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example (hG : Frozen.UnitOperator l L G) (P : Matrix d d ℝ)
    {a : ℝ} (ha : 0 < a) :
    Frozen.UnitOperator l L (fun M ↦ (G (P + a • M) - G P) / a) :=
  rescale_operator hG P ha

example (e : d → V) (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u)
    (ht : IsSupersolution e G u)
    {P : V → ℝ} (hP : ContDiff ℝ 2 P) {H : Matrix d d ℝ}
    (hH : ∀ z, hessian e P z = H) (hzero : G H = 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hin : ball x r ⊆ ball (0:V) 1)
    (hbound : ∀ y ∈ ball x r, |u y-P y| ≤ b) :
    let W := fun y ↦ (u (x+r • y) - P (x+r • y))/b
    let G' := fun M ↦ (G (H + (b/r^2) • M) - G H) / (b/r^2)
    ContinuousOn W (ball 0 1) ∧ IsSubsolution e G' W ∧ IsSupersolution e G' W ∧
    ∀ y ∈ ball (0:V) 1, |W y| ≤ 1 :=
  zoom_solution hc hs ht hP hH hzero hr hb hin hbound
