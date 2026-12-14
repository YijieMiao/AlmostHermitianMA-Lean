module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (h : Approx J v z R u f) {a : ℝ} (ha : a < u z)
    (hr : 0 < r) (hr' : r < R) :
    0 < volume (ball z r ∩ {x | a < u x}) :=
  Approx.essential h ha hr hr'

end MAKH.BT
