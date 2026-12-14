module

public import MAKH.QuotientReflection
public import MAKH.TwoPointGap

@[expose] public section
noncomputable section
open Matrix Set Filter Topology MAKH.Paired
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Unitary

private theorem matrix_normalizing_basis {B : Matrix ι ι ℂ} (hB : B.PosDef) :
    ∃ V : (Matrix ι ι ℂ)ˣ, B = star (V : Matrix ι ι ℂ) * V := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  have hu : IsUnit R := isUnit_of_mul_isUnit_right (hR ▸ hB.isUnit : IsUnit (star R * R))
  obtain ⟨V, rfl⟩ := hu
  exact ⟨V, hR⟩

private theorem volume_contraction {A : Matrix ι ι ℂ}
    (hA : A.PosDef) (hA1 : A ≤ 1) :
    1 ≤ (A.det.re)⁻¹ • A := by
  let e := hA.isHermitian.eigenvalues
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i ↦ (e i : ℂ)
  have hdiag : star U * A * U = diagonal d := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    exact h
  have hback : U * diagonal d * star U = A := by
    have h := hA.isHermitian.spectral_theorem.symm
    rw [conjStarAlgAut_apply] at h
    exact h
  have hU : star U * U = 1 := hA.isHermitian.eigenvectorUnitary.property.1
  have hU' : U * star U = 1 := hA.isHermitian.eigenvectorUnitary.property.2
  have he : ∀ i, 0 < e i := hA.eigenvalues_pos
  have hle : ∀ i, e i ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hA1 U
    rw [hdiag, mul_one, hU] at h
    intro i
    have h₀ := (Matrix.le_iff.mp h).diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h₀
    exact (Complex.le_def.mp (sub_nonneg.mp h₀)).1
  have ha := (Complex.pos_iff.mp hA.det_pos).1
  have hgap (i : ι) : 1 ≤ (A.det.re)⁻¹ * e i := by
    apply (le_inv_mul_iff₀ ha).mpr
    rw [mul_one]
    apply (Real.log_le_log_iff ha (he i)).mp
    apply neg_le_neg_iff.mp
    rw [matrix_log_det_eq_sum hA, ← Finset.sum_neg_distrib]
    exact Finset.single_le_sum (f := fun j ↦ -Real.log (e j))
      (fun j _ ↦ neg_nonneg.mpr (Real.log_nonpos (he j).le (hle j)))
      (Finset.mem_univ i)
  have hD : 1 ≤ (A.det.re)⁻¹ • diagonal d := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    apply Complex.le_def.mpr
    simpa [d, Complex.smul_re, Complex.smul_im] using hgap i
  have h := star_right_conjugate_le_conjugate hD U
  rwa [mul_one, hU', mul_smul_comm, smul_mul_assoc, hback] at h

/-- Rayleigh comparison by the full determinant ratio. No bound on the
smallest eigenvalue of either positive definite matrix is required. -/
theorem det_ratio_order {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hNB : N ≤ B) :
    B ≤ (B.det.re / N.det.re) • N := by
  have hB : B.PosDef := by
    simpa using hN.add_posSemidef (Matrix.le_iff.mp hNB)
  obtain ⟨V, hR⟩ := matrix_normalizing_basis hB
  let T := (↑(V⁻¹) : Matrix ι ι ℂ)
  let A := star T * N * T
  have hA : A.PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (Units.isUnit V⁻¹)).mpr hN
  have ht : (V : Matrix ι ι ℂ) * T = 1 := V.mul_inv
  have ht' : T * (V : Matrix ι ι ℂ) = 1 := V.inv_mul
  have hn : star (V : Matrix ι ι ℂ) * A * V = N := by
    unfold A
    rw [← mul_assoc, ← mul_assoc, ← star_mul, ht', star_one, one_mul, mul_assoc, ht', mul_one]
  have hA1 : A ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hNB T
    rw [hR, ← mul_assoc, ← star_mul, ht, star_one, one_mul, ht] at h
    exact h
  have hlog : Real.log B.det.re - Real.log N.det.re = - Real.log A.det.re := by
    have h := matrix_log_det_congruence hA V.isUnit
    rw [hn] at h
    have h' := matrix_log_det_congruence Matrix.PosDef.one V.isUnit
    rw [mul_one, ← hR, det_one, Complex.one_re, Real.log_one] at h'
    linarith only [h, h']
  have ha := (Complex.pos_iff.mp hA.det_pos).1
  have hb := (Complex.pos_iff.mp hB.det_pos).1
  have hN' := (Complex.pos_iff.mp hN.det_pos).1
  have hh : B.det.re/N.det.re = (A.det.re)⁻¹ := by
    rw [← Real.exp_log (div_pos hb hN'), ← Real.exp_log (inv_pos.mpr ha),
      Real.log_div hb.ne' hN'.ne', Real.log_inv, hlog]
  rw [hh]
  have h := star_left_conjugate_le_conjugate (volume_contraction hA hA1) (V : Matrix ι ι ℂ)
  rwa [mul_one, ← hR, mul_smul_comm, smul_mul_assoc, hn] at h

end MAKH.TwoPoint
