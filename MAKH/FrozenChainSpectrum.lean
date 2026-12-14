module

public import MAKH.FrozenChainDifference

@[expose] public section

open Matrix Unitary
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace MAKH.Frozen

variable {d : Type*}
variable [Fintype d] [DecidableEq d]

private theorem real_trace_mono {X Y H : Matrix d d ℝ} (h : X ≤ Y) (hH : H.PosSemidef) :
    (X * H).trace ≤ (Y * H).trace := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  have htr := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same U).trace_nonneg
  rw [← Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, ← hU, Matrix.trace_mul_comm,
    sub_mul, Matrix.trace_sub] at htr
  exact sub_nonneg.mp htr

/-- The upper Pucci test is equivalent, on real symmetric matrices, to existence
of an admissible coefficient giving a nonnegative contraction. The coefficient
may depend on the test. The eigenvalue endpoints are not enlarged. -/
theorem pucciUpper_iff {l L : ℝ} (hl : l ≤ L) {H : Matrix d d ℝ} (hh : H.IsHermitian) :
    PucciUpper l L H ↔ ∃ A : Matrix d d ℝ, l • (1 : Matrix d d ℝ) ≤ A ∧
      A ≤ L • (1 : Matrix d d ℝ) ∧ 0 ≤ (A * H).trace := by
  constructor
  · intro hp
    let U : Matrix d d ℝ := hh.eigenvectorUnitary
    let e := hh.eigenvalues
    let p := fun i => max (e i) 0
    let n := fun i => max (-e i) 0
    let f := fun i => if 0 ≤ e i then L else l
    let R : (d → ℝ) → Matrix d d ℝ := fun t => U * diagonal t * star U
    have hback : R e = H := by
      have h := hh.spectral_theorem.symm
      rw [conjStarAlgAut_apply] at h
      exact h
    have hU : U * star U = 1 := hh.eigenvectorUnitary.property.2
    have hU' : star U * U = 1 := hh.eigenvectorUnitary.property.1
    have htrace (t) : (R t).trace = ∑ i, t i := by
      unfold R
      rw [trace_mul_cycle,hU',one_mul,trace_diagonal]
    have hps (t : d → ℝ) (ht : ∀ i, 0 ≤ t i) : (R t).PosSemidef :=
      (PosSemidef.diagonal ht).mul_mul_conjTranspose_same U
    have hr : H = R p - R n := by
      rw [← hback]
      unfold R
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      congr 3
      ext i
      simp only [p,n]
      grind
    have hpu := hp _ _ (hps p (fun _ => le_max_right _ _))
      (hps n (fun _ => le_max_right _ _)) hr
    rw [htrace,htrace] at hpu
    refine ⟨R f,?_,?_,?_⟩
    · have hf : l • (1 : Matrix d d ℝ) ≤ diagonal f := by
        rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
        apply Matrix.PosSemidef.diagonal
        intro i
        apply sub_nonneg.mpr
        simp [f]
        split <;> order
      have h := star_right_conjugate_le_conjugate hf U
      rwa [mul_smul_comm, mul_one, smul_mul_assoc, hU] at h
    · have hf : diagonal f ≤ L • (1 : Matrix d d ℝ) := by
        rw [Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
        apply Matrix.PosSemidef.diagonal
        intro i
        apply sub_nonneg.mpr
        simp [f]
        split <;> order
      have h := star_right_conjugate_le_conjugate hf U
      rwa [mul_smul_comm, mul_one, smul_mul_assoc, hU] at h
    · have heq : R f * H = R (fun i => f i * e i) := by
        rw [← hback]
        unfold R
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hU', one_mul,← Matrix.mul_assoc (diagonal f),
          Matrix.diagonal_mul_diagonal]
      rw [heq,htrace]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib] at hpu
      refine hpu.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      by_cases hi : 0 ≤ e i
      · simp [f,p,n,hi]
      · simp [f,p,n,hi,max_eq_right (not_le.mp hi).le,max_eq_left (neg_nonneg.mpr (not_le.mp hi).le)]
  · rintro ⟨A,hl',hL',h⟩ P N hp hn he
    have h₁ := real_trace_mono hl' hn
    have h₂ := real_trace_mono hL' hp
    rw [he,mul_sub,trace_sub] at h
    rw [smul_mul_assoc,one_mul,trace_smul,smul_eq_mul] at h₁ h₂
    exact h.trans (sub_le_sub h₂ h₁)

end MAKH.Frozen
