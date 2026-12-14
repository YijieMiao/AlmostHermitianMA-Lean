module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MAKH MAKH.BT Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {J : E →L[ℝ] E} {K : Set E} {u : E → ℝ} {n : ℕ}

example (h : SmoothPSH J u K) (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (x : E) (hx : x ∈ K) :
    (matrix J v u x).PosSemidef ∧ 0 ≤ density J v u x ∧ ContinuousOn (density J v u) K :=
  ⟨h.posSemidef hJ v x hx,h.nonneg hJ v x hx,h.continuousOn v⟩

example {v : Fin n → E} (hv : SpansComplex J v) (hJ : ∀ X, J (J X) = -X)
    (b : Fin n → E) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ f : E → ℝ, ∀ y, density J b f y = c * density J v f y :=
  hv.density_factor hJ b

assert_no_sorry MAKH.BT.SmoothPSH.continuousOn
#print axioms MAKH.BT.SmoothPSH.continuousOn
assert_no_sorry MAKH.BT.formPair_positive
#print axioms MAKH.BT.formPair_positive
assert_no_sorry MAKH.BT.levi_constant
#print axioms MAKH.BT.levi_constant
assert_no_sorry MAKH.BT.SmoothPSH.posSemidef
#print axioms MAKH.BT.SmoothPSH.posSemidef
assert_no_sorry MAKH.BT.SmoothPSH.nonneg
#print axioms MAKH.BT.SmoothPSH.nonneg
assert_no_sorry MAKH.BT.realize
#print axioms MAKH.BT.realize
assert_no_sorry MAKH.BT.SpansComplex
#print axioms MAKH.BT.SpansComplex
assert_no_sorry MAKH.BT.formPair_realize
#print axioms MAKH.BT.formPair_realize
assert_no_sorry MAKH.BT.matrix_change
#print axioms MAKH.BT.matrix_change
assert_no_sorry MAKH.BT.SpansComplex.density_factor
#print axioms MAKH.BT.SpansComplex.density_factor
