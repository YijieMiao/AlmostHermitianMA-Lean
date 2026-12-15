module
public import Paper.BTRecursion
public import MAKH.BTFrameChange
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Polarization into minors

A cofactor of an arbitrary matrix reduces to determinants of principal
submatrices after complex shears. There is no nondegeneracy requirement.
-/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory Matrix
open scoped ContDiff MatrixOrder ComplexOrder
namespace MAKH.BT
set_option maxHeartbeats 1800000
variable {n : ℕ}

theorem lin_principal (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i : Fin (n+1)) :
    lin A (single i i 1) = (A.submatrix i.succAbove i.succAbove).det := by
  unfold lin
  rw [Finset.sum_eq_single i]
  · rw [Matrix.det_succ_row _ i, Finset.sum_eq_single i]
    · have he : (A.updateRow i (single i i 1 i)).submatrix i.succAbove i.succAbove =
          A.submatrix i.succAbove i.succAbove := by
        ext j k
        simp [i.succAbove_ne j]
      rw [he, ← two_mul, pow_mul]
      simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  · intro j _ hj
    apply det_eq_zero_of_row_eq_zero j
    intro k
    simp [hj.symm]
  · simp

theorem lin_shear (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin n} (hne : i ≠ j) (c : ℂ) :
    let P := transvection i j (-c)
    let Q := transvection i j c
    lin A (Qᴴ * (single i i 1 * Q)) = lin (Pᴴ * (A * P)) (single i i 1) := by
  intro P Q
  have hPQ : Q * P = 1 := by simp [P,Q,transvection_mul_transvection_same i j hne]
  have hd : P.det = 1 := det_transvection_of_ne i j hne _
  have h := hasDerivAt_det_line A (Qᴴ * (single i i 1 * Q))
  have he : (fun t : ℝ => (A + t • (Qᴴ * (single i i 1 * Q))).det) =
      fun t : ℝ => (Pᴴ * (A * P) + t • single i i 1).det := by
    funext t
    have hd' (B : Matrix (Fin n) (Fin n) ℂ) : B.det = (Pᴴ * (B * P)).det := by
      rw [det_mul,det_mul,det_conjTranspose,hd]
      simp
    rw [hd',Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,Matrix.mul_assoc,hPQ,Matrix.mul_one,← Matrix.mul_assoc Pᴴ Qᴴ,
      ← conjTranspose_mul,hPQ,conjTranspose_one,Matrix.one_mul]
  rw [he] at h
  exact h.unique (hasDerivAt_det_line _ _)

theorem lin_shear_expand (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (c : ℂ) :
    let Q := transvection i j c
    lin A (Qᴴ * (single i i 1 * Q)) =
    lin A (single i i 1) + c * lin A (single i j 1) +
      (star c * lin A (single j i 1) + star c * c * lin A (single j j 1)) := by
  intro Q
  have hs (k l : Fin n) (a : ℂ) : lin A (single k l a) = a * lin A (single k l 1) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using lin_smul A (single k l 1) a
  simp only [Q,transvection,conjTranspose_add,conjTranspose_one,conjTranspose_single,
    Matrix.add_mul,Matrix.mul_add,Matrix.single_mul_single_same,
    mul_one,one_mul,lin_add]
  rw [hs i j c,hs j i (star c),hs j j (star c * c)]
  ring

theorem lin_offDiag (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin n} (hne : i ≠ j) :
    let U := transvection i j (-1 : ℂ)
    let V := transvection i j (-Complex.I)
    lin A (single i j 1) =
     (1/2 : ℂ) * ((lin (Uᴴ * (A * U)) (single i i 1) -
       (lin A (single i i 1) + lin A (single j j 1))) -
      Complex.I * (lin (Vᴴ * (A * V)) (single i i 1) -
       (lin A (single i i 1) + lin A (single j j 1)))) := by
  intro U V
  dsimp only [U,V]
  rw [← lin_shear A hne 1,← lin_shear A hne Complex.I,lin_shear_expand,lin_shear_expand]
  simp only [star_one,Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

end MAKH.BT
