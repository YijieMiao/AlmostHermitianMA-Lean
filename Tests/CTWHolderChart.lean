module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ≥0}

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {ι : Type*} {p : ι → M} {K : ι → Set E}
local notation "I₀" => 𝓘(ℝ,E)

example (hK : CoordinateCover p K) (hα : 0 < α) (hα' : α < 1) (x : M) :
    ∃ U ∈ 𝓝 (chartAt E x x), ∀ f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 f →
      (∀ i, ∃ L, HolderOnWith L α (fderiv ℝ (fderiv ℝ (localPotential E f (p i))))
        (interior (K i))) →
      ∃ L, HolderOnWith L α (fderiv ℝ (fderiv ℝ (localPotential E f x))) U :=
  MAKH.CTW.holder_chart hK hα hα' x

assert_no_sorry MAKH.CTW.holder_chart
#print axioms MAKH.CTW.holder_chart
assert_no_sorry MAKH.CTW.holder_chart_comp
#print axioms MAKH.CTW.holder_chart_comp

assert_no_sorry MAKH.CTW.HolderChart.smooth
#print axioms MAKH.CTW.HolderChart.smooth
assert_no_sorry MAKH.CTW.HolderChart.pair
#print axioms MAKH.CTW.HolderChart.pair
assert_no_sorry MAKH.CTW.HolderChart.comp
#print axioms MAKH.CTW.HolderChart.comp
assert_no_sorry MAKH.CTW.HolderChart.clm
#print axioms MAKH.CTW.HolderChart.clm
assert_no_sorry MAKH.CTW.HolderChart.add
#print axioms MAKH.CTW.HolderChart.add

end MAKH.CTW
