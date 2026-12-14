module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Matrix
omit [MeasurableSpace E] [BorelSpace E] in

example (hv : SpansComplex J v) :
    ∃ L : E →L[ℝ] (Fin n → ℂ), ∀ x, realize J v (L x) = x :=
  SpansComplex.coordinates hv

omit [MeasurableSpace E] [BorelSpace E] in

example (hv : SpansComplex J v)
    (hJ : ∀ X, J (J X) = -X) {K : Set E} (w : E → Fin n → E)
    (hw : ∀ i, ContinuousOn (fun x => w x i) K) :
    ∃ c : E → ℝ, ContinuousOn c K ∧ (∀ x, 0 ≤ c x) ∧
      ∀ x, ∀ φ : E → ℝ, ∀ y, density J (w x) φ y = c x * density J v φ y :=
  SpansComplex.continuous_factor hv hJ w hw

end MAKH.BT
