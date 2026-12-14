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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
example (J : E →L[ℝ] E) (v : Fin n → E) (u : E → ℝ) (c : ℝ) :
    density J v (fun y => u y + c) = density J v u :=
  density_add_const J v u c

example {μ : Measure (ball z R)}
    {ν : ℕ → Measure (ball z R)} (h : Represents J v z R u μ)
    (hp : DecreasingPSH J z R u) (ha' : ∀ j, DecreasingPSH J z R (a j))
    (hn : ∀ j, Represents J v z R (a j) (ν j))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => a j x))
    (ht : ∀ x ∈ closedBall z R, Tendsto (fun j => a j x) atTop (𝓝 (u x)))
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    Tendsto (fun j => ∫ x : ball z R, g x ∂ν j) atTop (𝓝 (∫ x : ball z R, g x ∂μ)) :=
  Represents.monotone_convergence h hp ha' hn ha ht hg hs

end MAKH.BT
