module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MAKH MAKH.BT Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {J : E →L[ℝ] E} {n : ℕ} {z : E} {R : ℝ} {u : E → ℝ}

example (v : Fin n → E) (hJ : ∀ X, J (J X) = -X) (hR : 0 < R)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 u y)
    (hp : ∀ y ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 u y X X + Jet.d2 u y (J X) (J X)) :
    Approx J v z R u (density J v u) ∧ WeakEquation J v z R u (density J v u) :=
  ⟨approx_c2 v hR hu hp,weakEquation_c2 hJ v hR hu hp⟩

assert_no_sorry MAKH.BT.compact_extension
#print axioms MAKH.BT.compact_extension
assert_no_sorry MAKH.BT.jetNorm
#print axioms MAKH.BT.jetNorm
assert_no_sorry MAKH.BT.jetSpace
#print axioms MAKH.BT.jetSpace
assert_no_sorry MAKH.BT.mollify_hessian
#print axioms MAKH.BT.mollify_hessian
assert_no_sorry MAKH.BT.approximate_hessian
#print axioms MAKH.BT.approximate_hessian
assert_no_sorry MAKH.BT.tilt_compensation
#print axioms MAKH.BT.tilt_compensation
assert_no_sorry MAKH.BT.tilted_d2
#print axioms MAKH.BT.tilted_d2
assert_no_sorry MAKH.BT.c2_sequence
#print axioms MAKH.BT.c2_sequence
assert_no_sorry MAKH.BT.density_of_hessian
#print axioms MAKH.BT.density_of_hessian
assert_no_sorry MAKH.BT.approx_c2
#print axioms MAKH.BT.approx_c2
assert_no_sorry MAKH.BT.weakEquation_c2
#print axioms MAKH.BT.weakEquation_c2
