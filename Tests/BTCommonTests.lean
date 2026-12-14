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
    (hr : 0 < r) (hrR : r < R) {w b : ℕ → E → ℝ}
    (hw : DecreasesTo J z R u w) (hb : DecreasesTo J z R u b)
    {B : ℝ} (hB : 0 ≤ B)
    (hwb : ∀ j, ∀ x ∈ closedBall z R, |w j x| ≤ B)
    (hbb : ∀ j, ∀ x ∈ closedBall z R, |b j x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hsup : tsupport g ⊆ closedBall z r) :
    Tendsto (fun j => (∫ x in closedBall z R, g x * density J v (w j) x) -
      ∫ x in closedBall z R, g x * density J v (b j) x) atTop (𝓝 0) :=
  same_weak_limit hJ v hr hrR hw hb hB hwb hbb hg hsup

end MAKH.BT
