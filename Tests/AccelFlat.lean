module
import MAKH
import Mathlib.Util.AssertNoSorry

open Set Matrix MAKH MAKH.Flat
open scoped Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real

variable (n : ℕ)
local notation "Iₙ" => Fin n ⊕ Fin n
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
set_option maxHeartbeats 1300000

example :
    ∃ (e : Vₙ ≃L[ℝ] Cover n) (W : Matrix Iₙ (Fin n) ℂ),
      (∀ x i, e x i = (x (.inl i),x (.inr i))) ∧
      Frozen.gram W = (1/2 : ℝ) • 1 ∧ (Frozen.gram W).PosDef ∧
      (Frozen.gram W).map Complex.ofReal ∈ Frozen.window Iₙ (1/2) ∧
      ∀ {φ F : Torus n → ℝ} {b T : ℝ},
        ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ,ℝ) ∞ φ →
        (∀ p, exterior (omega φ p)^n =
          Real.exp (F p+b) • (exterior (background (n:=n)))^n) →
        (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
        (∀ p, MAKH.Flat.trace (omega φ p) ≤ T) →
        ∀ x : Vₙ,
          let A := 1+Frozen.project W (Frozen.hessian e₀ (φ ∘ project ∘ e) x)
          A.PosDef ∧ A.det.re = Real.exp (F (project (e x))+b) ∧ A.trace.re ≤ T :=
  MAKH.Flat.frozen_coordinates n
assert_no_sorry MAKH.Flat.splitCoordinates
#print axioms MAKH.Flat.splitCoordinates
assert_no_sorry MAKH.Flat.splitRoot
#print axioms MAKH.Flat.splitRoot
assert_no_sorry MAKH.Flat.splitFrame
#print axioms MAKH.Flat.splitFrame
assert_no_sorry MAKH.Flat.splitFrame_gram
#print axioms MAKH.Flat.splitFrame_gram
assert_no_sorry MAKH.Flat.splitFrame_window
#print axioms MAKH.Flat.splitFrame_window
assert_no_sorry MAKH.Flat.torusVector
#print axioms MAKH.Flat.torusVector
assert_no_sorry MAKH.Flat.torusVector_apply
#print axioms MAKH.Flat.torusVector_apply
assert_no_sorry MAKH.Flat.torusVector_J
#print axioms MAKH.Flat.torusVector_J
assert_no_sorry MAKH.Flat.splitFrame_vector
#print axioms MAKH.Flat.splitFrame_vector
assert_no_sorry MAKH.Flat.split_projection
#print axioms MAKH.Flat.split_projection
assert_no_sorry MAKH.Flat.split_matrix
#print axioms MAKH.Flat.split_matrix
assert_no_sorry MAKH.Flat.frozen_coordinates
#print axioms MAKH.Flat.frozen_coordinates
