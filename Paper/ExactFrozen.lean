module
public import MAKH.FrozenEstimate
public import MAKH.FrozenChainSpectrum

/-! Section 6.1. The ellipticity inequalities yield the Lipschitz bound in the
operator norm, with dimension factor 2n, by splitting a symmetric increment.
The frozen operator below is the same supporting-plane extension as the one
used in the quadratic iteration. -/
@[expose] public section

open Matrix Unitary Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Frozen

variable {d ι : Type*} [Fintype d] [Fintype ι] [DecidableEq ι] [DecidableEq d]
variable {κ η : ℝ}
set_option maxHeartbeats 1200000

/-- Positive and negative spectral parts, with the sum of their traces. -/
theorem spectral_split {D : Matrix d d ℝ} (hD : D.IsHermitian) :
    ∃ Dp Dm : Matrix d d ℝ, Dp.PosSemidef ∧ Dm.PosSemidef ∧ D = Dp - Dm ∧
      (Dp + Dm).trace = ∑ i, |hD.eigenvalues i| ∧
      (Dp + Dm).trace ≤ Fintype.card d * ‖D‖ := by
  let U : Matrix d d ℝ := hD.eigenvectorUnitary
  let e := hD.eigenvalues
  let p := fun i => max (e i) 0
  let m := fun i => max (-e i) 0
  let R : (d → ℝ) → Matrix d d ℝ := fun t => U * diagonal t * star U
  have he : R e = D := by
    have h := hD.spectral_theorem.symm
    rw [conjStarAlgAut_apply] at h
    exact h
  have hU : star U * U = 1 := hD.eigenvectorUnitary.property.1
  have htrace (t) : (R t).trace = ∑ i, t i := by
    unfold R
    rw [trace_mul_cycle,hU,one_mul,trace_diagonal]
  have hps (t : d → ℝ) (ht : ∀ i, 0 ≤ t i) : (R t).PosSemidef :=
    (PosSemidef.diagonal ht).mul_mul_conjTranspose_same U
  have hd : D = R p - R m := by
    rw [← he]
    unfold R
    rw [← sub_mul, ← mul_sub, diagonal_sub]
    congr 3
    ext i
    simp only [p,m]
    grind
  have tr : (R p + R m).trace = ∑ i, |hD.eigenvalues i| := by
    rw [trace_add,htrace,htrace,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change max (e i) 0 + max (-e i) 0 = |e i|
    rcases le_total 0 (e i) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,abs_of_nonpos h]
  refine ⟨_,_,hps p (fun _ => le_max_right _ _),hps m (fun _ => le_max_right _ _),hd,tr,?_⟩
  rw [tr]
  calc
    _ ≤ ∑ _i : d, ‖D‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let : Nonempty d := ⟨i⟩
      rw [← Real.norm_eq_abs]
      exact spectrum.norm_le_norm_of_mem (hD.eigenvalues_mem_spectrum_real i)
    _ = _ := by simp

/-- Step 2. Both increments start at P − D₋. -/
theorem op_lipschitz_symmetric (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (P : Matrix d d ℝ) {D : Matrix d d ℝ} (hD : D.IsHermitian) :
    |op κ E W (P+D) - op κ E W P| ≤
       Fintype.card d * (1/(2*κ*η)) * ‖D‖ := by
  obtain ⟨Dp,Dm,hp,hm,he,_,ht⟩ := spectral_split hD
  let Y := P-Dm
  let F := op κ E W
  have h (N : Matrix d d ℝ) (hn : N.PosSemidef) :
      0 ≤ F (Y+N) - F Y ∧ F (Y+N) - F Y ≤ 1/(2*κ*η)*N.trace := by
    obtain ⟨hl,hu⟩ := op_elliptic hκ h₁ E hw Y hn
    refine ⟨(mul_nonneg (by positivity) hn.trace_nonneg).trans hl,?_⟩
    rw [show 1/(2*κ*η) = κ⁻¹*(η⁻¹/2) by field_simp]
    exact hu
  obtain ⟨hl,hu⟩ := h Dp hp
  obtain ⟨hl',hu'⟩ := h Dm hm
  have he₁ : P+D = Y+Dp := by rw [he]; unfold Y; abel
  have he₂ : Y+Dm = P := sub_add_cancel _ _
  rw [he₂] at hl' hu'
  change |F (P+D) - F P| ≤ _
  rw [he₁]
  calc
    _ ≤ (F (Y+Dp) - F Y) + (F P - F Y) := abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ 1/(2*κ*η)*(Dp+Dm).trace := by
      rw [trace_add,mul_add]
      exact add_le_add hu hu'
    _ ≤ 1/(2*κ*η)*(Fintype.card d * ‖D‖) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end MAKH.Frozen
