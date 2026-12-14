module

public import MAKH.ViscTests
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

/-- Only require upper contacts by *smooth* tests whose forms are
strictly positive on a neighbourhood of the contact point. -/
def PositiveUpper (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (v F : M → ℝ) (b : ℝ) : Prop :=
  ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∀ q : E → ℝ, ContDiff ℝ ∞ q → IsLocalMax (localPotential E v p - q) z →
    (∀ᶠ y in 𝓝 z, ∀ X, X ≠ 0 →
      0 < localForm (inFrame J p) (inFrameForm ωg p) q y X (inFrame J p y X)) →
    ∃ r, testDensity n hw hχ p z q r ∧ Real.exp (F ((extChartAt I₀ p).symm z) + b) ≤ r

/-- General upper-test assumptions from the viscosity formulation
imply the restricted contact principle without any lower tests. -/
theorem positiveUpper_of_upper {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {v F : M → ℝ} {b : ℝ} (ht : ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → IsLocalMax (localPotential E v p - q) z →
    ∃ r, testDensity n hw hχ p z q r ∧ Real.exp (F ((extChartAt I₀ p).symm z) + b) ≤ r) :
    PositiveUpper n hw hχ v F b :=
  fun p z hz q hq hm _ ↦ ht p z hz q (hq.contDiffAt.of_le (by simp)) hm

end MAKH.AH

