module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

open MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [ConnectedSpace M]

example (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (h : CommonBT n J ωg u φ) (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    (hp : ∀ p X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X)) :
    ∃ c : ℝ, ∀ p, u p - φ p = c :=
  MAKH.PaperOne.blocki_of_c2_positive hd hJ hw h hφ hp

assert_no_sorry MAKH.BT.Represents.translate
#print axioms MAKH.BT.Represents.translate
assert_no_sorry MAKH.BT.Represents.transfer
#print axioms MAKH.BT.Represents.transfer
assert_no_sorry MAKH.BT.contact_common_measure
#print axioms MAKH.BT.contact_common_measure
assert_no_sorry MAKH.PaperOne.common_test_density
#print axioms MAKH.PaperOne.common_test_density
assert_no_sorry MAKH.PaperOne.CommonBT
#print axioms MAKH.PaperOne.CommonBT
assert_no_sorry MAKH.PaperOne.CommonBT.positive_upper
#print axioms MAKH.PaperOne.CommonBT.positive_upper
assert_no_sorry MAKH.PaperOne.blocki_of_c2_positive
#print axioms MAKH.PaperOne.blocki_of_c2_positive

