module
public import MAKH.BTDifferential
public import MAKH.BTDet

@[expose] public section
noncomputable section
open Filter Topology Set Matrix
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {J : E →L[ℝ] E} {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ}

theorem dir_det (J : E →L[ℝ] E) (X : E)
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    dir J X (fun y => (M y).det) x =
      lin (M x) (Matrix.of fun i j => dir J X (fun y => M y i j) x) := by
  unfold dir
  rw [fderiv_det ht, fderiv_det ht,← lin_smul,← lin_add]
  rfl

def flux (M : E → Matrix (Fin n) (Fin n) ℂ) (P : Fin n → E → ℂ)
    (i : Fin n) (y : E) := ((M y).updateRow i (fun j => P j y)).det

set_option maxHeartbeats 1100000 in
/-- Piola cancellation for a matrix whose rows are complex directional
derivatives. No strict positivity or matrix inverse is needed. -/
theorem piola (J : E →L[ℝ] E) (v : Fin n → E) (P : Fin n → E → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x)
    (hP : ∀ j, DifferentiableAt ℝ (P j) x)
    (hs : ∀ i k j, dir J (v i) (fun y => M y k j) x = dir J (v k) (fun y => M y i j) x) :
    ∑ i, dir J (v i) (flux M P i) x =
      lin (M x) (Matrix.of fun i j => dir J (v i) (P j) x) := by
  let U := fun i y => (M y).updateRow i (fun j => P j y)
  have hU (i k j) : DifferentiableAt ℝ (fun y => U i y k j) x := by
    by_cases h : k=i
    · subst k
      simpa only [U,updateRow_self] using hP j
    simpa only [U,updateRow_ne h] using hM k j
  let T := fun i k => ((U i x).updateRow k
    (fun j => dir J (v i) (fun y => U i y k j) x)).det
  have hdet (i) : dir J (v i) (flux M P i) x = ∑ k, T i k :=
    dir_det J (v i) (hU i)
  have hc (i k : Fin n) (h : i ≠ k) : T i k = -(T k i) := by
    simp only [T,U,updateRow_ne h,updateRow_ne h.symm]
    simp_rw [hs i k]
    exact swap_rows _ h _ _
  have hdiag (i : Fin n) : T i i =
      ((M x).updateRow i (fun j => dir J (v i) (P j) x)).det := by
    simp only [T,U,updateRow_self,updateRow_idem]
  simp_rw [hdet]
  have hsum (i : Fin n) : ∑ k, (T i k + T k i) = 2*T i i := by
    rw [Finset.sum_eq_single i]
    · ring
    · intro k _ hk
      rw [hc i k (Ne.symm hk),neg_add_cancel]
    · simp
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hsum i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (f:=fun i k => T k i)] at h
  have he : ∑ i, ∑ k, T i k = ∑ i, T i i := by
    rw [← two_mul] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  rw [he]
  exact Finset.sum_congr rfl (fun i _ => hdiag i)

end MAKH.BT
