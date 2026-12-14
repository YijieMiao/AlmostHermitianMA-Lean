module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u f : E → ℝ) : Prop :=
  Approx J v z R u f

example (h : Approx J v z R u f) :
    ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B :=
  Approx.bounded h

example (h : Approx J v z R u f) :
    AEStronglyMeasurable u (volume.restrict (closedBall z R)) :=
  Approx.measurable h

end MAKH.BT
