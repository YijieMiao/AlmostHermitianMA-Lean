module

import MAKH

open MeasureTheory MAKH.Profile Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {h : ℝ → E} {v : E} {A : ℝ}

example (smooth : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 h t)
    (centered : (∫ z, h z ∂intervalLaw) = 0) (A0 : 0 ≤ A)
    (small : (∫ z, ‖deriv h z - v‖ ^ 2 ∂intervalLaw) ≤ A ^ 2) :
    ∀ z ∈ Icc (-1 : ℝ) 1, ‖h z - z • v‖ ≤ 2*A :=
  interval_poincare smooth centered A0 small

example (smooth : ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 h t)
    (centered : (∫ z, h z ∂intervalLaw) = 0) (A0 : 0 ≤ A)
    (small : (∫ z, ‖deriv h z - v‖ ^ 2 ∂intervalLaw) ≤ A ^ 2) :
    ‖coeff intervalLaw id h - v‖ ≤ 2*A / √(1/3) ∧
    (∀ z ∈ Icc (-1 : ℝ) 1, ‖h z - z • coeff intervalLaw id h‖ ≤ 2*A + 2*A / √(1/3)) ∧
    ‖h 0‖ ≤ 2*A :=
  interval_almost_line smooth centered A0 small

example (hh : MemLp h 2 intervalLaw) (b : E) :
    ‖coeff intervalLaw id h - b‖ ≤
      √(∫ z, ‖h z - z • b‖ ^ 2 ∂intervalLaw) / √(1/3) :=
  interval_coeff_L2 hh b
