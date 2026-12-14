module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Metric Filter Topology Set MeasureTheory MAKH.BT

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {z : E} {u : E → ℝ} {R : ℝ}

example (hJ : ∀ X, J (J X) = -X)
    (hb : ∃ B : ℝ, ∀ y ∈ ball z R, |u y| ≤ B) :
    UpperSemicontinuousOn u (ball z R) ∧ LineSubmean J u (ball z R) ↔
      ∀ r : ℝ, 0 < r → r < R → DecreasingPSH J z r u :=
  MAKH.BT.line_iff_decreasing hJ hb

end

open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

open MAKH MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M]

example (h : BoundedLineBT n J ωg u F) :
    ∃ C : ℝ, ∀ y, |u y| ≤ C :=
  MAKH.PaperOne.BoundedLineBT.bounded h

example (h : CommonBT n J ωg u φ) :
    ∀ f ∈ ({u,φ} : Set (M → ℝ)), ∃ C : ℝ, ∀ y, |f y| ≤ C :=
  MAKH.PaperOne.CommonBT.bounded h

assert_no_sorry MAKH.BT.line_iff_decreasing
#print axioms MAKH.BT.line_iff_decreasing
assert_no_sorry MAKH.PaperOne.globally_bounded_of_local_potential
#print axioms MAKH.PaperOne.globally_bounded_of_local_potential
assert_no_sorry MAKH.PaperOne.BoundedLineBT.bounded
#print axioms MAKH.PaperOne.BoundedLineBT.bounded
assert_no_sorry MAKH.PaperOne.CommonBT.bounded
#print axioms MAKH.PaperOne.CommonBT.bounded

