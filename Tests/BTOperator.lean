module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (J : E →L[ℝ] E) (z : E) (R : ℝ) : Type _ :=
  BoundedPSH J z R

omit [MeasurableSpace E] [BorelSpace E] in
example (h : SmoothPSH J u (closedBall z R)) :
    DecreasingPSH J z R u ∧ ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B :=
  SmoothPSH.bounded h

example {μ : Measure (ball z R)} (h : Represents J v z R u μ)
    (hJ : ∀ X, J (J X) = -X) (hu : SmoothPSH J u (closedBall z R)) :
    μ = weightedVolume z R (density J v u) :=
  Represents.smooth h hJ hu

example (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ)
    (A : BoundedPSH J z R → Measure (ball z R)) : Prop :=
  IsMonotoneExtension J v z R A

example (hJ : ∀ X, J (J X) = -X)
    {A : BoundedPSH J z R → Measure (ball z R)} :
    IsMonotoneExtension J v z R A ↔ ∀ u : BoundedPSH J z R, Represents J v z R u.val (A u) :=
  monotone_extension_iff hJ

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (z : E) (hR : 0 < R) :
    ∃! A : BoundedPSH J z R → Measure (ball z R), IsMonotoneExtension J v z R A :=
  exists_unique_extension hJ v z hR

end MAKH.BT
