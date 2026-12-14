module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

example (J : E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    (hf : ContDiff ℝ ∞ f) :
    ∃ a b : E → ℝ, SmoothPSH J a K ∧ SmoothPSH J b K ∧ f = a - b :=
  test_span J hK hf

end MAKH.BT
