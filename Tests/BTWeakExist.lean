module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
example {w : ℕ → E → ℝ} (h : DecreasesTo J z R u w)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) : DecreasesTo J z R u (w ∘ τ) :=
  DecreasesTo.comp h hτ

example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hp : DecreasingPSH J z R u)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    ∃ a : ℝ, ∀ w, DecreasesTo J z R u w →
      Tendsto (fun j => ∫ x in closedBall z R, g x * density J v (w j) x) atTop (𝓝 a) :=
  weak_limit hJ v hR hp hu hg hs

end MAKH.BT
