module

import MAKH

open MAKH Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : ℝ} {w w₀ : E → ℝ} {x : E}

example (hb : 0 < b) (hc : ContinuousOn w (closedBall 0 1))
    (hd : ContDiffOn ℝ 2 w (ball 0 1)) (hbd : ∀ y, ‖y‖ = 1 → w 0 + b ≤ w y) :
    ball (0 : E →L[ℝ] ℝ) (b / 2) ⊆ (fderiv ℝ w) '' contactSet w b :=
  contact_slopes hb hc hd hbd

example (hx : x ∈ contactSet w b) (hw : ContDiffAt ℝ 2 w x) :
    (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ w) x v v) ∧
      ‖fderiv ℝ w x‖ ≤ b / 2 ∧ w x ≤ w 0 + b / 2 :=
  contact_estimates hx hw

example (hb : 0 < b) (hc : ContinuousOn w₀ (closedBall 0 1))
    (hd : ContDiffOn ℝ 2 w₀ (ball 0 1)) (hmin : IsMinOn w₀ (closedBall 0 1) 0) :
    let f := fun x : E ↦ w₀ x + b * ‖x‖ ^ 2
    ball (0 : E →L[ℝ] ℝ) (b / 2) ⊆ (fderiv ℝ f) '' contactSet f b ∧
      ∀ x ∈ contactSet f b, (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v) ∧
      ‖fderiv ℝ w₀ x‖ ≤ 5 * b / 2 ∧ f x ≤ f 0 + b / 2 :=
  quadratic_contact hb hc hd hmin

example [MeasurableSpace E] [OpensMeasurableSpace E] (hd : ContDiffOn ℝ 2 w (ball 0 1))
    (b : ℝ) : MeasurableSet (contactSet w b) :=
  measurableSet_contactSet hd b
