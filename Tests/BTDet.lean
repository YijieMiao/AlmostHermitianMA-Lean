module
import MAKH
import Mathlib.Util.AssertNoSorry
open Matrix MAKH.BT
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

example (A B : Matrix (Fin n) (Fin n) ℂ) : lin A B = ∑ i, (A.updateRow i (B i)).det := rfl
example (A B C : Matrix (Fin n) (Fin n) ℂ) : lin A (B+C) = lin A B + lin A C := lin_add A B C
example (A B C : Matrix (Fin n) (Fin n) ℂ) : lin A (B-C) = lin A B - lin A C := lin_sub A B C
example (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : lin A (c • B) = c * lin A B := lin_smul A B c
example (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : lin A (c • B) = c • lin A B := lin_real_smul A B c
example {A : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    star (lin A B) = lin A Bᴴ := lin_star B hA
example {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (lin A B).re := lin_nonneg hA hB
example (A : Matrix (Fin n) (Fin n) ℂ) {i k : Fin n} (hik : i ≠ k) (P Q : Fin n → ℂ) :
    ((A.updateRow i P).updateRow k Q).det = - ((A.updateRow k P).updateRow i Q).det :=
  swap_rows A hik P Q
example (A B : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (A + t • B).det) (lin A B) 0 := hasDerivAt_det_line A B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
example (ht : ∀ i j, DifferentiableAt ℝ (fun y => u y i j) x) (X : E) :
    DifferentiableAt ℝ (fun y => (u y).det) x ∧
    fderiv ℝ (fun y => (u y).det) x X =
      lin (u x) (Matrix.of fun i j => fderiv ℝ (fun y => u y i j) x X) :=
  ⟨MAKH.BT.differentiableAt_det ht,MAKH.BT.fderiv_det ht X⟩
assert_no_sorry MAKH.BT.lin
#print axioms MAKH.BT.lin
assert_no_sorry MAKH.BT.lin_add
#print axioms MAKH.BT.lin_add
assert_no_sorry MAKH.BT.lin_smul
#print axioms MAKH.BT.lin_smul
assert_no_sorry MAKH.BT.lin_sub
#print axioms MAKH.BT.lin_sub
assert_no_sorry MAKH.BT.lin_real_smul
#print axioms MAKH.BT.lin_real_smul
assert_no_sorry MAKH.BT.swap_rows
#print axioms MAKH.BT.swap_rows
assert_no_sorry MAKH.BT.differentiableAt_det
#print axioms MAKH.BT.differentiableAt_det
assert_no_sorry MAKH.BT.fderiv_det
#print axioms MAKH.BT.fderiv_det
assert_no_sorry MAKH.BT.hasDerivAt_det_line
#print axioms MAKH.BT.hasDerivAt_det_line
assert_no_sorry MAKH.BT.lin_star
#print axioms MAKH.BT.lin_star
assert_no_sorry MAKH.BT.lin_conj
#print axioms MAKH.BT.lin_conj
assert_no_sorry MAKH.BT.lin_nonneg
#print axioms MAKH.BT.lin_nonneg
example (ht : ∀ i j, ContDiffAt ℝ 1 (fun y => u y i j) x) :
    ContDiffAt ℝ 1 (fun y => (u y).det) x := MAKH.BT.contDiffAt_det ht
assert_no_sorry MAKH.BT.contDiffAt_det
#print axioms MAKH.BT.contDiffAt_det
