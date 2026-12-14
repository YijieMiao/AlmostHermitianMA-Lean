module

public import MAKH.Matrix
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace MAKH
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant bound on every eigenvalue in MA Remark 3.5. -/
theorem eigenvalue_bounds {A : Matrix ι ι ℂ} (hA : A.PosDef) (i : ι) :
    A.det.re / A.trace.re ^ (Fintype.card ι - 1) ≤ hA.isHermitian.eigenvalues i ∧
      hA.isHermitian.eigenvalues i ≤ A.trace.re := by
  let e := hA.isHermitian.eigenvalues
  have hp (j : ι) : 0 < e j := hA.eigenvalues_pos j
  have htr : A.trace.re = ∑ j, e j := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, ← RCLike.ofReal_sum]
    rfl
  have hle (j : ι) : e j ≤ A.trace.re := by
    rw [htr]
    exact Finset.single_le_sum (f := e) (fun k _ => (hp k).le) (Finset.mem_univ j)
  have hpos : 0 < A.trace.re := (hp i).trans_le (hle i)
  refine ⟨(div_le_iff₀ (pow_pos hpos _)).mpr ?_, hle i⟩
  have hdet : A.det.re = ∏ j, e j := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hdet, ← Finset.mul_prod_erase _ e (Finset.mem_univ i)]
  have hb := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
    (fun j _ => (hp j).le) (fun j _ => hle j)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hb
  exact mul_le_mul_of_nonneg_left hb (hp i).le

theorem matrix_sandwich {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {a b : ℝ}
    (he : ∀ i, a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b) :
    a • (1 : Matrix ι ι ℂ) ≤ A ∧ A ≤ b • (1 : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let d : ι → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have hback : U * diagonal d * star U = A := by
    have h := hA.spectral_theorem.symm
    rw [conjStarAlgAut_apply] at h
    exact h
  have hU : U * star U = 1 := hA.eigenvectorUnitary.property.2
  have h₁ : a • (1 : Matrix ι ι ℂ) ≤ diagonal d := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    apply Complex.le_def.mpr
    simpa [d, Complex.smul_re, Complex.smul_im] using (he i).1
  have h₂ : diagonal d ≤ b • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    apply sub_nonneg.mpr
    apply Complex.le_def.mpr
    simpa [d, Complex.smul_re, Complex.smul_im] using (he i).2
  constructor
  · have h := star_right_conjugate_le_conjugate h₁ U
    rwa [hback, mul_smul_comm, mul_one, smul_mul_assoc, hU] at h
  · have h := star_right_conjugate_le_conjugate h₂ U
    rwa [hback, mul_smul_comm, mul_one, smul_mul_assoc, hU] at h

/-- MA Remark 3.5. The constant depends only on the dimension, c and T.
No lower bound on the spectrum is required in the preceding log-det calculation. -/
theorem uniform_ellipticity {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ A : Matrix ι ι ℂ, A.PosDef →
      c ≤ A.det.re → A.trace.re ≤ T →
      κ • (1 : Matrix ι ι ℂ) ≤ A ∧ A ≤ κ⁻¹ • (1 : Matrix ι ι ℂ) := by
  let k := Fintype.card ι - 1
  let κ := min (1/2 : ℝ) (min T⁻¹ (c / T ^ k))
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro A hA hd ht
  apply matrix_sandwich hA.isHermitian
  intro i
  obtain ⟨h₁,h₂⟩ := eigenvalue_bounds hA i
  have ht₀ : 0 < A.trace.re := (hA.eigenvalues_pos i).trans_le h₂
  constructor
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      ((div_le_div_of_nonneg_right hd (pow_pos hT k).le).trans
        ((div_le_div_of_nonneg_left (hc.le.trans hd) (pow_pos ht₀ k)
          (pow_le_pow_left₀ ht₀.le ht k)).trans h₁))
  · exact h₂.trans (ht.trans ((le_inv_comm₀ hT hk).mpr
      ((min_le_right _ _).trans (min_le_left _ _))))

end MAKH
