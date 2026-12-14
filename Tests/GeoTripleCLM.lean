module

import MAKH

open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example [FiniteDimensional ℝ E] {A D : ℝ → E →L[ℝ] E} {s : Set ℝ} {t : ℝ} :
    (∀ X Y : E, HasDerivWithinAt (fun u => inner ℝ (A u X) Y)
      (inner ℝ (D t X) Y) s t) → HasDerivWithinAt A (D t) s t :=
  clm_derivative_of_inner (D := D)

example {B : E →L[ℝ] E} {C : ℝ} : 0 ≤ C →
    (∀ X Y : E, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖inner ℝ (B X) Y‖ ≤ C) → ‖B‖ ≤ C :=
  clm_norm_of_inner
