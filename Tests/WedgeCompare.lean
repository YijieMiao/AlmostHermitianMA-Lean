module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace MAKH.AH

open MAKH.Intrinsic MAKH.ExteriorForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {A B : E →L[ℝ] E →L[ℝ] ℝ}
  {hs : ∀ X Y, A X Y = -A Y X} {ht : ∀ X Y, B X Y = -B Y X}
  {α β : E [⋀^Fin 2]→L[ℝ] ℝ} {c : ℝ}

example (hs : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, B X Y = -B Y X)
    (hα : ∀ X Y, α ![X,Y] = A X Y) (hβ : ∀ X Y, β ![X,Y] = B X Y) (n : ℕ) (c : ℝ) :
    α.wedgePow n = c • β.wedgePow n ↔ realWedge A hs ^ n = c • realWedge B ht ^ n :=
  MAKH.AH.wedgePow_iff_realWedge hs ht hα hβ n c

example (hβ : ∀ X Y, β ![X,Y] = B X Y)
    (h : realWedge B ht ^ n ≠ 0) : β.wedgePow n ≠ 0 :=
  MAKH.AH.wedgePow_ne_zero_of_realWedge hβ h

assert_no_sorry MAKH.AH.forms_realWedge
#print axioms MAKH.AH.forms_realWedge
assert_no_sorry MAKH.AH.wedgePow_iff_realWedge
#print axioms MAKH.AH.wedgePow_iff_realWedge
assert_no_sorry MAKH.AH.wedgePow_of_realWedge
#print axioms MAKH.AH.wedgePow_of_realWedge
assert_no_sorry MAKH.AH.wedgePow_ne_zero_of_realWedge
#print axioms MAKH.AH.wedgePow_ne_zero_of_realWedge
assert_no_sorry MAKH.ExteriorForms.forms
#print axioms MAKH.ExteriorForms.forms
assert_no_sorry MAKH.ExteriorForms.forms_apply
#print axioms MAKH.ExteriorForms.forms_apply
assert_no_sorry MAKH.ExteriorForms.paired_generators
#print axioms MAKH.ExteriorForms.paired_generators
assert_no_sorry MAKH.ExteriorForms.paired_eval
#print axioms MAKH.ExteriorForms.paired_eval
assert_no_sorry MAKH.ExteriorForms.homogeneous_power
#print axioms MAKH.ExteriorForms.homogeneous_power
assert_no_sorry MAKH.ExteriorForms.forms_pow
#print axioms MAKH.ExteriorForms.forms_pow
assert_no_sorry MAKH.ExteriorForms.wedgePow_eq_iff
#print axioms MAKH.ExteriorForms.wedgePow_eq_iff

end MAKH.AH
