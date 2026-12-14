module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Metric Filter Topology Set MeasureTheory MAKH.BT
open scoped ContDiff

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : E →L[ℝ] E} {z : E} {u : E → ℝ} {R r : ℝ}

example (hJ : ∀ X, J (J X) = -X)
    (hu : UpperSemicontinuousOn u (ball z R))
    (hb : ∃ B : ℝ, ∀ y ∈ ball z R, |u y| ≤ B)
    (hs : LineSubmean J u (ball z R)) (hr : 0 < r) (hrR : r < R) :
    DecreasingPSH J z r u :=
  MAKH.BT.decreasing_of_submean hJ hu hb hs hr hrR

example (hp : DecreasingPSH J z R u)
    (hJ : ∀ X, J (J X) = -X)
    (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B) :
    LineSubmean J u (closedBall z R) :=
  MAKH.BT.DecreasingPSH.line_submean hp hJ hb

end

assert_no_sorry MAKH.BT.angular
#print axioms MAKH.BT.angular
assert_no_sorry MAKH.BT.angular_prob
#print axioms MAKH.BT.angular_prob
assert_no_sorry MAKH.BT.spin
#print axioms MAKH.BT.spin
assert_no_sorry MAKH.BT.LineSubmean
#print axioms MAKH.BT.LineSubmean
assert_no_sorry MAKH.BT.spin_continuous
#print axioms MAKH.BT.spin_continuous
assert_no_sorry MAKH.BT.spin_bound
#print axioms MAKH.BT.spin_bound
assert_no_sorry MAKH.BT.spin_smul
#print axioms MAKH.BT.spin_smul
assert_no_sorry MAKH.BT.spin_mul
#print axioms MAKH.BT.spin_mul
assert_no_sorry MAKH.BT.spin_one
#print axioms MAKH.BT.spin_one
assert_no_sorry MAKH.BT.mean_poly
#print axioms MAKH.BT.mean_poly
assert_no_sorry MAKH.BT.hessian_of_submean
#print axioms MAKH.BT.hessian_of_submean
assert_no_sorry MAKH.BT.spin_kernel
#print axioms MAKH.BT.spin_kernel
assert_no_sorry MAKH.BT.spin_integral
#print axioms MAKH.BT.spin_integral
assert_no_sorry MAKH.BT.convolution_majorizes
#print axioms MAKH.BT.convolution_majorizes
assert_no_sorry MAKH.BT.convolution_submean
#print axioms MAKH.BT.convolution_submean
assert_no_sorry MAKH.BT.line_regularize
#print axioms MAKH.BT.line_regularize
assert_no_sorry MAKH.BT.decreasing_of_regularize
#print axioms MAKH.BT.decreasing_of_regularize
assert_no_sorry MAKH.BT.decreasing_of_submean
#print axioms MAKH.BT.decreasing_of_submean
assert_no_sorry MAKH.BT.laplacian_on_line
#print axioms MAKH.BT.laplacian_on_line
assert_no_sorry MAKH.BT.smooth_psh_sphere
#print axioms MAKH.BT.smooth_psh_sphere
assert_no_sorry MAKH.BT.SmoothPSH.line_submean
#print axioms MAKH.BT.SmoothPSH.line_submean
assert_no_sorry MAKH.BT.DecreasingPSH.line_submean
#print axioms MAKH.BT.DecreasingPSH.line_submean
assert_no_sorry MAKH.BT.Approx.shrink
#print axioms MAKH.BT.Approx.shrink
assert_no_sorry MAKH.BT.submean_and_measures
#print axioms MAKH.BT.submean_and_measures
assert_no_sorry MAKH.BT.instIsHaarMeasureCircleAngular
#print axioms MAKH.BT.instIsHaarMeasureCircleAngular

