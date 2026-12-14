module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open InnerProductSpace Laplacian

omit [MeasurableSpace E] [BorelSpace E] in

example (J : E →L[ℝ] E) :
    ∃ T : EuclideanSpace ℝ (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E)) →L[ℝ] E,
      Function.Surjective T ∧ ∀ {s : Set E}, IsOpen s → ∀ {g : E → ℝ},
        SmoothPSH J g s → ∀ x, T x ∈ s → 0 ≤ Δ (g ∘ T) x :=
  exists_lift J

end MAKH.BT
