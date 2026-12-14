module

import MAKH

open MeasureTheory Set MAKH.Profile
open scoped ENNReal

example : intervalLaw = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := rfl

example : IsProbabilityMeasure intervalLaw := intervalLaw_probability

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t, f t ∂intervalLaw) = (2 : ℝ)⁻¹ • ∫ t in (-1 : ℝ)..1, f t :=
  integral_intervalLaw f

example : intervalLaw.support = Icc (-1 : ℝ) 1 := intervalLaw_support

example : ∀ᵐ x ∂intervalLaw, |x| ≤ 1 := intervalLaw_bound

example : MemLp (fun x : ℝ => x) 2 intervalLaw := intervalLaw_memLp

example : (∫ x, x ∂intervalLaw) = 0 := intervalLaw_mean

example : (∫ x, x ^ 2 ∂intervalLaw) = 1/3 := intervalLaw_second
