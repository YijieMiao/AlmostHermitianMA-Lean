module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section

open MeasureTheory MAKH.AH MAKH.Riemannian MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1700000


variable [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

example (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (ha : PotentialAtlas J ωg)
    (hu : solution n hw hw u F 0) : BoundedWeak n J ωg u F :=
  MAKH.PaperOne.boundedWeak_of_solution hd hJ hw ha hu

assert_no_sorry MAKH.PaperOne.boundedWeak_of_solution
#print axioms MAKH.PaperOne.boundedWeak_of_solution

end MAKH.PaperOne
