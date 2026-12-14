module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open scoped CompactlySupported
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

example {s : Set E} (hs : IsOpen s) (g : C_c(↥s, ℝ)) :
    ∃ f : E → ℝ, Continuous f ∧ tsupport f ⊆ s ∧ ∀ x : s, f x = g x :=
  extend_test hs g

omit [MeasurableSpace E] [BorelSpace E] in
example {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    ∃ φ : C_c(↥(ball z R), ℝ), ∀ x : ball z R, φ x = g x :=
  restrict_test hg hs

end MAKH.BT
