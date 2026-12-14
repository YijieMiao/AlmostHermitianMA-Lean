module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {a : ℕ → E → ℝ} {w : ℕ → ℕ → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in

example
    (hw : ∀ j, DecreasesTo J z R (a j) (w j))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => a j x))
    (ht : ∀ x ∈ closedBall z R, Tendsto (fun j => a j x) atTop (𝓝 (u x)))
    (hq : ContinuousOn q (closedBall z R)) (hle : ∀ x ∈ closedBall z R, u x ≤ q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ x ∈ closedBall z R, w j k x ≤ q x + ε :=
  array_below hw ha ht hq hle hε

end MAKH.BT
