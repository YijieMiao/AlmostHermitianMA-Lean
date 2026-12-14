module

import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Flat Set
open scoped ContDiff Manifold

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n ⊕ Fin n)

example (e : V ≃L[ℝ] Cover n) :
    ∃ D : ℝ, 0 < D ∧
      (∀ x y : V, flatDist (project (e x)) (project (e y)) ≤ D * ‖x-y‖) ∧
      ∀ φ : Torus n → ℝ, ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ →
        let u := φ ∘ project ∘ e
        ContDiff ℝ ∞ u ∧ ∃ H : ℝ, 0 ≤ H ∧
          IsGreatest (range (fun z => ‖Jet.d2 u z‖)) H ∧
          (∀ z, ‖fderiv ℝ u z‖ ≤ D*H) ∧ hessSup φ ≤ D*H :=
  cover_bounds e

example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃L[ℝ] Cover n) {φ : Torus n → ℝ}
    (hφ : ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ z, ‖Jet.d2 (φ ∘ project ∘ e) z‖ ≤ H) :
    hessSup φ ≤ n * ‖e.symm.toContinuousLinearMap‖^2 * H :=
  lift_hessSup e hφ hH hd

assert_no_sorry MAKH.Flat.flatDist_cover_le
#print axioms MAKH.Flat.flatDist_cover_le
assert_no_sorry MAKH.Flat.section_bound_flat
#print axioms MAKH.Flat.section_bound_flat
assert_no_sorry MAKH.Flat.periodic_greatest
#print axioms MAKH.Flat.periodic_greatest
assert_no_sorry MAKH.Flat.lift_smooth_flat
#print axioms MAKH.Flat.lift_smooth_flat
assert_no_sorry MAKH.Flat.lift_d2_periodic
#print axioms MAKH.Flat.lift_d2_periodic
assert_no_sorry MAKH.Flat.lift_d2_greatest
#print axioms MAKH.Flat.lift_d2_greatest
assert_no_sorry MAKH.Flat.lift_gradient
#print axioms MAKH.Flat.lift_gradient
assert_no_sorry MAKH.Flat.hessSize_bound
#print axioms MAKH.Flat.hessSize_bound
assert_no_sorry MAKH.Flat.lift_hessSup
#print axioms MAKH.Flat.lift_hessSup
assert_no_sorry MAKH.Flat.cover_bounds
#print axioms MAKH.Flat.cover_bounds
