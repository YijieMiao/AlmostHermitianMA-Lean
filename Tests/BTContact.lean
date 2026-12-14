module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
example {w : ℕ → E → ℝ}
    (hw : ∀ j, ContinuousOn (w j) (sphere z r))
    (hq : ContinuousOn q (sphere z r))
    (ha : ∀ x ∈ sphere z r, Antitone (fun j => w j x))
    (ht : ∀ x ∈ sphere z r, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hlt : ∀ x ∈ sphere z r, u x < q x) :
    ∀ᶠ j in atTop, ∀ x ∈ sphere z r, w j x < q x :=
  boundary_strict hw hq ha ht hlt

example {d : ℕ → E → ℝ} {w : E → ℝ} (hr : r < R)
    (hw : ContinuousOn w (closedBall z r)) (hq : ContinuousOn q (closedBall z r))
    (hlt : ∀ x ∈ sphere z r, w x < q x)
    (hweak : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x * d j x) atTop
        (𝓝 (∫ x in closedBall z R, g x * f x))) :
    Tendsto (fun j => ∫ x in closedBall z r, (max (w x - q x) 0)^2 * d j x) atTop
      (𝓝 (∫ x in closedBall z r, (max (w x - q x) 0)^2 * f x)) :=
  fixed_test hr hw hq hlt hweak

end MAKH.BT
