module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {ψ P : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

example {w : ℕ → E → ℝ} (h : DecreasesTo J z R (u+ψ) w)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) (v : Fin n → E) :
    DecreasesTo J z R (u+P) (fun j x => w j x - (ψ x - P x)) ∧
      ∀ j, ∀ x ∈ closedBall z R,
        density J v (fun y => w j y - (ψ y - P y)) x = density J v (w j) x :=
  DecreasesTo.change_potential h hJ hψ hP he v

example {μ : Measure (ball z R)} (h : Represents J v z R (u+ψ) μ)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) :
    Represents J v z R (u+P) μ :=
  Represents.change_potential h hJ hψ hP he

example (h : Approx J v z R (u+ψ) f)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) :
    Approx J v z R (u+P) f :=
  Approx.change_potential h hJ hψ hP he

end MAKH.BT
