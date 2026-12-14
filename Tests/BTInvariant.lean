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

omit [MeasurableSpace E] [BorelSpace E] in

example (hd : Module.finrank ℝ E = 2*n) :
    Nonempty (E ≃ₗ[ℝ] (Fin n → ℂ)) :=
  reference_exists hd

example {μ : Measure (ball z R)} {ν : Measure (ball p r)}
    (h : Represents J v z R (u+ψ) μ) {b : Fin n → E}
    (h' : Represents I b p r (u ∘ T + P) ν)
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
    (hb : SpansComplex I b) (B : E ≃ₗ[ℝ] (Fin n → ℂ))
    (hp : DecreasingPSH J z R (u+ψ))
    (hu : ∃ C : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ C)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball p r) :
    ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
      (∀ x ∈ closedBall p r, G (T x) = g x) ∧
      (∫ x : ball p r, g x ∂ν) / frameVolume B I b =
        (∫ y : ball z R, G y ∂μ) / frameVolume B J v :=
  Represents.invariant h h' hJ hI hv hK hM hT hi hC hψ hP he hb B hp hu hg hs

end MAKH.BT
