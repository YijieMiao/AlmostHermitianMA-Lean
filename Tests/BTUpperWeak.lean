module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Filter Topology Set Metric MAKH MAKH.AH MAKH.Intrinsic
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
    [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hF : Continuous F)
    (hlocal : ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
      ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      ∀ v : Fin n → E, BT.Approx j v z r (localPotential E u p + ψ)
        (fun y => Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y)) :
    PositiveUpper n hw hw u F 0 :=
  MAKH.AH.positiveUpper_of_approx hd hJ hw hF hlocal

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hF : Continuous F)
    (hlocal : ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
      ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      BT.DecreasingPSH j z r (localPotential E u p + ψ) ∧
      (∃ B : ℝ, ∀ y ∈ closedBall z r, |(localPotential E u p + ψ) y| ≤ B) ∧
      ∃ v : Fin n → E, BT.SpansComplex j v ∧
      BT.WeakEquation j v z r (localPotential E u p + ψ)
        (fun y => Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y)) :
    PositiveUpper n hw hw u F 0 :=
  MAKH.AH.positiveUpper_of_weak hd hJ hw hF hlocal

assert_no_sorry MAKH.AH.bt_compensate
#print axioms MAKH.AH.bt_compensate
assert_no_sorry MAKH.AH.bt_frame
#print axioms MAKH.AH.bt_frame
assert_no_sorry MAKH.AH.bt_testDensity
#print axioms MAKH.AH.bt_testDensity
assert_no_sorry MAKH.AH.bt_psh
#print axioms MAKH.AH.bt_psh
assert_no_sorry MAKH.AH.bt_chart_density_continuous
#print axioms MAKH.AH.bt_chart_density_continuous
assert_no_sorry MAKH.AH.positiveUpper_of_approx
#print axioms MAKH.AH.positiveUpper_of_approx
assert_no_sorry MAKH.AH.positiveUpper_of_weak
#print axioms MAKH.AH.positiveUpper_of_weak
