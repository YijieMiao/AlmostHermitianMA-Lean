module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}
variable {I : E →L[ℝ] E} {T : OpenPartialHomeomorph E E} {p : E} {ψ P a : E → ℝ}

example {w : ℕ → E → ℝ}
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hw : DecreasesTo J z R (u+ψ) w)
    (hu : ∃ B : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ B) (b : Fin n → E) :
    ∃ l : ℕ → E → ℝ, DecreasesTo I p r (u ∘ T + P) l ∧
      (∃ B : ℝ, ∀ j, ∀ x ∈ closedBall p r, |l j x| ≤ B) ∧
      ∃ c : E → ℝ, ContinuousOn c (closedBall p r) ∧ (∀ x, 0 ≤ c x) ∧
        (∀ x ∈ closedBall p r, density I b P x = c x * density J v ψ (T x)) ∧
        ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball p r →
          ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
            (∀ x ∈ closedBall p r, G (T x) = g x * c x / |(fderiv ℝ T x).det|) ∧
            (∀ j, (∫ y in closedBall z R, G y * density J v (w j) y) =
              ∫ x in closedBall p r, g x * density I b (l j) x) ∧
            ∀ a : E → ℝ, (∫ y in closedBall z R, G y * (a y * density J v ψ y)) =
              ∫ x in closedBall p r, g x * (a (T x) * density I b P x) :=
  overlap_data hJ hI hv hK hM hT hi hC hψ hP he hw hu b

example
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (h : Approx J v z R (u+ψ) (fun y => a y * density J v ψ y)) (b : Fin n → E) :
    Approx I b p r (u ∘ T + P) (fun x => a (T x) * density I b P x) :=
  Approx.overlap hJ hI hv hK hM hT hi hC hψ hP he h b

end MAKH.BT
