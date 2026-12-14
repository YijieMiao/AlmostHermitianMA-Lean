module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Filter Topology MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
namespace MAKH.Profile
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [CompleteSpace E]
  {z : α → ℝ} {σ ρ B P : ℝ}


example [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (u : ℕ → Lp E 2 μ) (hu : ∀ i, u i ∈ feasible μ ρ)
    (hp : Tendsto (fun i ↦ cost μ z B (u i)) atTop (𝓝 P)) :
    ∃ v ∈ feasible (E:=E) μ ρ, ∃ p : ℕ → ℕ, StrictMono p ∧
      (∀ L : Lp E 2 μ →L[ℝ] ℝ, Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v))) ∧
      Tendsto (fun i ↦ coeff μ z (u (p i))) atTop (𝓝 (coeff μ z v)) ∧
      cost μ z B v ≤ P ∧
      Tendsto (fun i ↦ ‖u (p i) - v‖ ^ 2) atTop (𝓝 ((P - cost μ z B v)/(1+B))) :=
  MAKH.Profile.feasible_weak_limit hz hσ hs hρ hB u hu hp

assert_no_sorry MAKH.Profile.feasible_weak_limit
#print axioms MAKH.Profile.feasible_weak_limit

end MAKH.Profile
