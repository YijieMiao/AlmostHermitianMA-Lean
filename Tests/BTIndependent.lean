module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) {w b : ℕ → E → ℝ}
    (hw : DecreasesTo J z R u w) (hb : DecreasesTo J z R u b)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    Tendsto (fun j => (∫ x in closedBall z R, g x * density J v (w j) x) -
      ∫ x in closedBall z R, g x * density J v (b j) x) atTop (𝓝 0) :=
  weak_independent hJ v hR hw hb hu hg hs

example (h : Approx J v z R u f) (hJ : ∀ X, J (J X) = -X)
    (hR : 0 < R) : WeakEquation J v z R u f :=
  Approx.weakEquation h hJ hR

example (hJ : ∀ X, J (J X) = -X) (hR : 0 < R) :
    Approx J v z R u f ↔ (∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) ∧
      DecreasingPSH J z R u ∧ WeakEquation J v z R u f :=
  approx_iff (v := v) hJ hR

end MAKH.BT
