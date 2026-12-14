module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u : E → ℝ)
    (μ : Measure (ball z R)) : Prop :=
  Represents J v z R u μ

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hp : DecreasingPSH J z R u)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) :
    ∃! μ : Measure (ball z R), Represents J v z R u μ :=
  exists_unique_measure hJ v hR hp hu

example (z : E) (R : ℝ) (f : E → ℝ) : Measure (ball z R) :=
  weightedVolume z R f

example (hf : ContinuousOn f (ball z R)) :
    (weightedVolume z R f).Regular :=
  weightedVolume_regular hf

example (hf : ContinuousOn f (ball z R))
    (hp : ∀ x ∈ ball z R, 0 ≤ f x) {g : E → ℝ} (hs : tsupport g ⊆ ball z R) :
    (∫ x : ball z R, g x ∂weightedVolume z R f) =
      ∫ x in closedBall z R, g x * f x :=
  integral_weightedVolume hf hp hs

example (hJ : ∀ X, J (J X) = -X) (hR : 0 < R)
    (hf : ContinuousOn f (ball z R)) (hp : ∀ x ∈ ball z R, 0 ≤ f x) :
    Approx J v z R u f ↔ (∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) ∧
      DecreasingPSH J z R u ∧ Represents J v z R u (weightedVolume z R f) :=
  approx_iff_measure hJ hR hf hp

end MAKH.BT
