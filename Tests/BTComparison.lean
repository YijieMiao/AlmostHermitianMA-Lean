module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (hJ : ∀ X, J (J X) = -X)
    (hs : Approx J v z R u f) (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ q : E → ℝ, SmoothPSH J q (closedBall z r) → (∀ x ∈ sphere z r, u x < q x) →
      (∫ x in closedBall z r, (max (u x - q x) 0)^2 * f x) ≤
        ∫ x in closedBall z r, (max (u x - q x) 0)^2 * density J v q x :=
  comparison hJ hs hf hR

end MAKH.BT
