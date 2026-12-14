module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example {x : E} (h : u =ᶠ[𝓝 x] q) :
    density J v u x = density J v q x :=
  density_local (v := v) h

example (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (hR : 0 < R)
    {w : ℕ → E → ℝ} {B : ℝ}
    (hw : ∀ j, SmoothPSH J (w j) (closedBall z R))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => w j x))
    (hb : ∀ j, ∀ x ∈ closedBall z R, |w j x| ≤ B)
    (hm : ∀ {a b : E → ℝ}, SmoothPSH J a (closedBall z R) →
      SmoothPSH J b (closedBall z R) → (∀ x ∈ closedBall z R, b x ≤ a x) →
      (∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) →
      (∫ x in closedBall z R, density J v a x) = (∫ x in closedBall z R, density J v b x) ∧
      (∫ x in closedBall z R, (a x - b x) * density J v b x) ≤
        (∫ x in closedBall z R, a x * density J v a x) -
        (∫ x in closedBall z R, b x * density J v b x)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ r : ℝ, r < r₀ → ∀ j k, j ≤ k →
        (∫ x in closedBall z r, (w j x - w k x) * density J v (w k) x) ≤ e j :=
  interior_cost hJ v hR hw ha hb hm

example (hJ : ∀ X, J (J X) = -X)
    (hs : Approx J v z R u f) (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R)
    (hm : ∀ {a b : E → ℝ}, SmoothPSH J a (closedBall z R) →
      SmoothPSH J b (closedBall z R) → (∀ x ∈ closedBall z R, b x ≤ a x) →
      (∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) →
      (∫ x in closedBall z R, density J v a x) = (∫ x in closedBall z R, density J v b x) ∧
      (∫ x in closedBall z R, (a x - b x) * density J v b x) ≤
        (∫ x in closedBall z R, a x * density J v a x) -
        (∫ x in closedBall z R, b x * density J v b x))
    (hc : ∀ {r : ℝ} {a b : E → ℝ}, 0 < r → SmoothPSH J a (closedBall z r) →
      SmoothPSH J b (closedBall z r) → (∀ x ∈ sphere z r, a x < b x) →
      (∫ x in closedBall z r, (max (a x - b x) 0)^2 * density J v a x) ≤
        (∫ x in closedBall z r, (max (a x - b x) 0)^2 * density J v b x)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < R ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ q : E → ℝ, SmoothPSH J q (closedBall z r) → (∀ x ∈ sphere z r, u x < q x) →
      (∫ x in closedBall z r, (max (u x - q x) 0)^2 * f x) ≤
        ∫ x in closedBall z r, (max (u x - q x) 0)^2 * density J v q x :=
  comparison_from_smooth hJ hs hf hR hm hc

end MAKH.BT
