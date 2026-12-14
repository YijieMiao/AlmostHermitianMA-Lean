module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open scoped CompactlySupported

example {d : ℕ → E → ℝ}
    (hd : ∀ j, ContinuousOn (d j) (closedBall z R))
    (hp : ∀ j, ∀ x ∈ closedBall z R, 0 ≤ d j x)
    (ht : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      ∃ a : ℝ, Tendsto (fun j => ∫ x in closedBall z R, g x*d j x) atTop (𝓝 a)) :
    ∃ μ : Measure (ball z R), μ.Regular ∧ ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x*d j x) atTop
        (𝓝 (∫ x : ball z R, g x ∂μ)) :=
  represent_test_limits hd hp ht

example {μ ν : Measure (ball z R)} (hm : μ.Regular) (hn : ν.Regular)
    (h : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂μ) = ∫ x : ball z R, g x ∂ν) : μ = ν :=
  equal_on_tests hm hn h

end MAKH.BT
