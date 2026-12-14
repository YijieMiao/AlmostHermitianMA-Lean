module

import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Boot Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "X" => EuclideanSpace ℝ (Fin (n+1))
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000

example (u : X → ℝ) (v p : X) {R : ℝ} (hR : 0 < R)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {N : ℝ≥0}
    (hu : ContDiffOn ℝ 2 u (ball p (3*R))) (h2 : HolderOnWith N α (Jet.d2 u) (ball p (3*R)))
    {l L : ℝ} {Ka K : ℝ≥0}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a : X → Matrix d d ℝ,
      UniformlyEllipticOn (ball p (2*R)) a l L ∧
      (∀ i j, HolderOnWith Ka α (fun x => a x i j) (ball p (2*R))) ∧
      HolderOnWith K α (fun x => Sharp.pair (a x) (Sharp.N (quotient u v t) x))
        (ball p (2*R))) :
    ∃ B : ℝ≥0, ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) (ball p R) ∧
      HolderOnWith B α (Jet.d2 (fun x => fderiv ℝ u x v)) (ball p R) :=
  MAKH.Boot.derivative_holder u v p hR hα hα' hu h2 he


example {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {U : Set X} (ho : IsOpen U)
    (z : X → Z) (u : X → ℝ) (F : Data X Z → ℝ)
    (hz : ContDiffOn ℝ 1 z U) (hz' : LocalHolder α U (fderiv ℝ z))
    (hu : ContDiffOn ℝ 2 u U) (hu' : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (he : ∀ x ∈ U, F (state z u x) = 0)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (hp : ∀ x ∈ U, ∀ v : X, v ≠ 0 →
      0 < D F (state z u x) (0,0,(innerSL ℝ v).smulRight (innerSL ℝ v))) :
    ∀ v : X, ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) U ∧
      LocalHolder α U (fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x v))) :=
  MAKH.Boot.first_step (n:=n) hα hα' ho z u F hz hz' hu hu' he hf hp

assert_no_sorry MAKH.Boot.quotient
#print axioms MAKH.Boot.quotient
assert_no_sorry MAKH.Boot.quotient_limit
#print axioms MAKH.Boot.quotient_limit
assert_no_sorry MAKH.Boot.quotient_contDiff
#print axioms MAKH.Boot.quotient_contDiff
assert_no_sorry MAKH.Boot.quotient_fderiv
#print axioms MAKH.Boot.quotient_fderiv
assert_no_sorry MAKH.Boot.quotient_hessian
#print axioms MAKH.Boot.quotient_hessian
assert_no_sorry MAKH.Boot.holder_quotient
#print axioms MAKH.Boot.holder_quotient
assert_no_sorry MAKH.Boot.shift_ball
#print axioms MAKH.Boot.shift_ball
assert_no_sorry MAKH.Boot.quotient_bound
#print axioms MAKH.Boot.quotient_bound
assert_no_sorry MAKH.Boot.bounded_jets
#print axioms MAKH.Boot.bounded_jets
assert_no_sorry MAKH.Boot.pass_holder
#print axioms MAKH.Boot.pass_holder
assert_no_sorry MAKH.Boot.derivative_holder
#print axioms MAKH.Boot.derivative_holder
assert_no_sorry MAKH.Boot.slopeMean
#print axioms MAKH.Boot.slopeMean
assert_no_sorry MAKH.Boot.slopeMean_self
#print axioms MAKH.Boot.slopeMean_self
assert_no_sorry MAKH.Boot.slopeMean_apply
#print axioms MAKH.Boot.slopeMean_apply
assert_no_sorry MAKH.Boot.slopeMean_dist
#print axioms MAKH.Boot.slopeMean_dist
assert_no_sorry MAKH.Boot.slopeMean_local
#print axioms MAKH.Boot.slopeMean_local
assert_no_sorry MAKH.Boot.holder_apply_neg
#print axioms MAKH.Boot.holder_apply_neg
assert_no_sorry MAKH.Boot.bound_difference
#print axioms MAKH.Boot.bound_difference
assert_no_sorry MAKH.Boot.slopeMean_holder
#print axioms MAKH.Boot.slopeMean_holder
assert_no_sorry MAKH.Boot.low
#print axioms MAKH.Boot.low
assert_no_sorry MAKH.Boot.holder_hessian
#print axioms MAKH.Boot.holder_hessian
assert_no_sorry MAKH.Boot.low_bounds
#print axioms MAKH.Boot.low_bounds
assert_no_sorry MAKH.Boot.quotient_pair
#print axioms MAKH.Boot.quotient_pair
assert_no_sorry MAKH.Boot.first_local
#print axioms MAKH.Boot.first_local
assert_no_sorry MAKH.Boot.first_step
#print axioms MAKH.Boot.first_step
