module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Bundle MAKH.AH MAKH.Intrinsic MAKH.Strong
open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J₀ : EndField E M} {ωg : TwoField E M} {p q₀ : M} {y : E} {I : E →L[ℝ] E}
    {ψ P : E → ℝ} {φ F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

example (hJ : IsComplexField J₀) (hr : 0 < r)
    (hj : ∀ t ∈ ball z R, inFrame J₀ q₀ t = J)
    (hi : ∀ x ∈ closedBall y r, ∀ᶠ t in 𝓝 x, inFrame J₀ p t = I)
    (hp : closedBall y r ⊆ (extChartAt I₀ p).target)
    (hq : ∀ x ∈ closedBall y r, (extChartAt I₀ p).symm x ∈ (chartAt E q₀).source)
    (hm : MapsTo (changeChart E p q₀) (closedBall y r) (ball z R))
    (hψ : ∀ t ∈ ball z R, ContDiffAt ℝ ∞ ψ t ∧
      ∀ X Y, Chart.complexHessian (fun _ => J) ψ t X Y = inFrameForm ωg q₀ t X Y)
    (hP : ∀ x ∈ closedBall y r, ContDiffAt ℝ ∞ P x ∧
      ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y = inFrameForm ωg p x X Y)
    (hv : SpansComplex J v)
    (h : Approx J v z R (localPotential E φ q₀ + ψ)
      (fun t => Real.exp (F ((extChartAt I₀ q₀).symm t)) * density J v ψ t)) (b : Fin n → E) :
    Approx I b y r (localPotential E φ p + P)
      (fun x => Real.exp (F ((extChartAt I₀ p).symm x)) * density I b P x) :=
  chart_overlap hJ hr hj hi hp hq hm hψ hP hv h b

end MAKH.BT
