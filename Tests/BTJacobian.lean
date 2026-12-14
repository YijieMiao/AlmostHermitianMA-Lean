module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example {p : E} (T : OpenPartialHomeomorph E E)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    {c : E → ℝ} (hc : ContinuousOn c (closedBall p r))
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball p r) :
    ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
      (∀ x ∈ closedBall p r, G (T x) = g x * c x / |(fderiv ℝ T x).det|) ∧
      ∀ d : E → ℝ, (∫ y in closedBall z R, G y * d y) =
        ∫ x in closedBall p r, g x * (c x * d (T x)) :=
  push_test T hK hM hT hi hc hg hs

end MAKH.BT
