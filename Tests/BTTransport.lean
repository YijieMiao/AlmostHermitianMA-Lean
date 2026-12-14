module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {I : E →L[ℝ] E} {T : E → E} {x : E} {ψ P : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

example
    (hT : ContDiffAt ℝ 2 T x)
    (hC : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ContDiffAt ℝ 2 ψ (T x)) (hP : ContDiffAt ℝ 2 P x)
    (he : ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hu : ContDiffAt ℝ 2 u (T x)) (X Y : E) :
    Chart.complexHessian (fun _ => I) (fun y => u (T y) - (ψ (T y) - P y)) x X Y =
      Chart.complexHessian (fun _ => J) u (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y) :=
  transport_hessian hT hC hψ hP he hu X Y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example
    (hC : ∀ Y, fderiv ℝ T x (I Y) = J (fderiv ℝ T x Y))
    (he : ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (b : Fin n → E) :
    density I b P x = density J (fun i => fderiv ℝ T x (b i)) ψ (T x) :=
  density_pullback hC he b

omit [MeasurableSpace E] [BorelSpace E] in

example {w : ℕ → E → ℝ} {p : E}
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hw : DecreasesTo J z R (u+ψ) w)
    (hu : ∃ B : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ B) :
    ∃ b : ℕ → E → ℝ, DecreasesTo I p r (u ∘ T + P) b ∧
      (∃ B : ℝ, ∀ j, ∀ x ∈ closedBall p r, |b j x| ≤ B) ∧
      ∀ j, ∀ x ∈ closedBall p r, ∀ a : Fin n → E, density I a (b j) x =
        density J (fun i => fderiv ℝ T x (a i)) (w j) (T x) :=
  transport_decreases hJ hI hM hT hC hψ hP he hw hu

end MAKH.BT
