module

import MAKH

open MAKH.Mollify
open scoped ContDiff

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x a b, (∀ z, ‖z‖ < δ → |f (x-z) - a| ≤ b) → |g x - a| ≤ b) ∧
      (∀ x y b, (∀ z, ‖z‖ < δ → |f (x-z) - f (y-z)| ≤ b) → |g x - g y| ≤ b) :=
  smooth_average hf hδ
