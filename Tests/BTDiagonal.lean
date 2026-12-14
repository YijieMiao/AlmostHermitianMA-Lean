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
    (hp : DecreasingPSH J z R u) {P : ℕ → ℕ → Prop}
    (hP : ∀ N : ℕ, ∃ j ≥ N, ∀ᶠ k in atTop, P j k) :
    ∃ τ : ℕ → ℕ × ℕ, (∀ i, P (τ i).1 (τ i).2) ∧
      DecreasesTo J z R u (fun i x => w (τ i).1 (τ i).2 x + (1/2:ℝ)^(i+1)) :=
  diagonal_decreases hw ha ht hp hP

end MAKH.BT
