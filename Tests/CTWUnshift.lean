module

import MAKH

open MAKH.CTW
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

example (a b : H →L[ℝ] K) (e : K) (m : H →L[ℝ] ℝ) (ha : IsCompactOperator a)
    (hker : ∀ x, (∀ y, shiftForm a b 0 x y + m x * ⟪e,a y⟫_ℝ = 0) → x = 0) :
    ∀ f : K, ∃! x, ∀ y, shiftForm a b 0 x y + m x * ⟪e,a y⟫_ℝ = ⟪f,a y⟫_ℝ :=
  weak_unshift a b e m ha hker

example (a b : H →L[ℝ] K) (e : K) (m : H →L[ℝ] ℝ) (ha : IsCompactOperator a)
    (hker : ∀ x, (∀ y, shiftForm a b 0 x y + m x * ⟪e,a y⟫_ℝ = 0) → x = 0) :
    ∃ L : H ≃L[ℝ] (H →L[ℝ] ℝ), ∀ x y, L x y = shiftForm a b 0 x y + m x * ⟪e,a y⟫_ℝ :=
  weak_unshift_equiv a b e m ha hker
