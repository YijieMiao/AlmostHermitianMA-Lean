module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MAKH MAKH.BT Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {J : E →L[ℝ] E} {n : ℕ} {v : Fin n → E} {z : E} {R : ℝ} {u ψ a : E → ℝ}

example (hJ : ∀ X, J (J X) = -X) (hv : SpansComplex J v)
    (hp : DecreasingPSH J z R u) (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B)
    (h : WeakEquation J v z R u (fun x => a x * density J v ψ x)) (b : Fin n → E) :
    Approx J b z R u (fun x => a x * density J b ψ x) :=
  (h.change_frame (a:=a) (ψ:=ψ) hJ hv b).approx hp hb

assert_no_sorry MAKH.BT.DecreasesTo
#print axioms MAKH.BT.DecreasesTo
assert_no_sorry MAKH.BT.DecreasingPSH
#print axioms MAKH.BT.DecreasingPSH
assert_no_sorry MAKH.BT.DecreasesTo.uniform_bound
#print axioms MAKH.BT.DecreasesTo.uniform_bound
assert_no_sorry MAKH.BT.WeakEquation
#print axioms MAKH.BT.WeakEquation
assert_no_sorry MAKH.BT.WeakEquation.approx
#print axioms MAKH.BT.WeakEquation.approx
assert_no_sorry MAKH.BT.WeakEquation.change_frame
#print axioms MAKH.BT.WeakEquation.change_frame
