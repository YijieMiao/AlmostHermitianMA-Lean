module
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace MAKH.BT
variable {n : ℕ}

/-- The determinant differential, written as the sum of the determinants
obtained by replacing one row of A by the corresponding row of B. -/
def lin (A B : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, (A.updateRow i (B i)).det

end MAKH.BT
