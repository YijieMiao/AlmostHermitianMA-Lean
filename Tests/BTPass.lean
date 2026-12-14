module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example {w d : ℕ → E → ℝ} {g : E → ℝ} (hr : 0 < r) (hr' : r < R)
    (hw : ∀ j, ContinuousOn (w j) (closedBall z r))
    (ha : ∀ x ∈ closedBall z r, Antitone (fun j => w j x))
    {B : ℝ} (hb : ∀ j, ∀ x ∈ closedBall z r, |w j x| ≤ B)
    (ht : ∀ x ∈ closedBall z r, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hd : ∀ k, ContinuousOn (d k) (closedBall z r))
    (hpos : ∀ k, ∀ x ∈ closedBall z r, 0 ≤ d k x)
    (hweak : ∀ b : E → ℝ, Continuous b → tsupport b ⊆ ball z R →
      Tendsto (fun k => ∫ x in closedBall z R, b x * d k x) atTop
        (𝓝 (∫ x in closedBall z R, b x * f x)))
    (hf : ContinuousOn f (closedBall z r))
    (hq : ContinuousOn q (closedBall z r))
    (hg : ContinuousOn g (closedBall z r))
    (hlt : ∀ x ∈ sphere z r, u x < q x)
    (hcomp : ∀ j, (∀ x ∈ sphere z r, w j x < q x) →
      (∫ x in closedBall z r, (max (w j x - q x) 0)^2 * d j x) ≤
        (∫ x in closedBall z r, (max (w j x - q x) 0)^2 * g x))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ j k, j ≤ k → (∫ x in closedBall z r, (w j x - w k x) * d k x) ≤ e j) :
    (∫ x in closedBall z r, (max (u x - q x) 0)^2 * f x) ≤
      ∫ x in closedBall z r, (max (u x - q x) 0)^2 * g x :=
  pass_comparison hr hr' hw ha hb ht hd hpos hweak hf hq hg hlt hcomp he herr

end MAKH.BT
