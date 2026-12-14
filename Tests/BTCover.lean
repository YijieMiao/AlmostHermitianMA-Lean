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

omit [MeasurableSpace E] [BorelSpace E] in
example (hv : SpansComplex J v) (L : E →L[ℝ] E)
    (hi : Function.Injective L) (hL : ∀ X, L (I X) = J (L X)) :
    ∃ b : Fin n → E, SpansComplex I b :=
  SpansComplex.preimage hv L hi hL

example (n : ℕ) (J₀ : EndField E M) (ωg : TwoField E M) (φ F : M → ℝ) (m : M) : Prop :=
  CoverAt n J₀ ωg φ F m

example (hJ : IsComplexField J₀)
    (hy : y ∈ (extChartAt I₀ p).target)
    (h : CoverAt n J₀ ωg φ F ((extChartAt I₀ p).symm y))
    (hr : 0 < r) (hp : closedBall y r ⊆ (extChartAt I₀ p).target)
    (hi : ∀ x ∈ closedBall y r, inFrame J₀ p x = I)
    (hP : ∀ x ∈ closedBall y r, ContDiffAt ℝ ∞ P x ∧
      ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y = inFrameForm ωg p x X Y) :
    (∃ b : Fin n → E, SpansComplex I b) ∧
    ∃ δ : ℝ, 0 < δ ∧ closedBall y δ ⊆ ball y r ∧ ∀ b : Fin n → E,
      Approx I b y δ (localPotential E φ p + P)
        (fun x => Real.exp (F ((extChartAt I₀ p).symm x)) * density I b P x) :=
  CoverAt.at_chart hJ hy h hr hp hi hP

end MAKH.BT
