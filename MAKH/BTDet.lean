module
public import MAKH.BTLinear
public import Mathlib.Analysis.Analytic.CPolynomial
public import MAKH.Normalization
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder MatrixOrder
namespace MAKH.BT

variable {n : ℕ}
set_option maxHeartbeats 1400000

theorem lin_add (A B C : Matrix (Fin n) (Fin n) ℂ) : lin A (B+C) = lin A B + lin A C := by
  unfold lin
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => det_updateRow_add A i (B i) (C i)

theorem lin_smul (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : lin A (c • B) = c * lin A B := by
  unfold lin
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => det_updateRow_smul A i c (B i)

theorem lin_sub (A B C : Matrix (Fin n) (Fin n) ℂ) : lin A (B-C) = lin A B - lin A C := by
  rw [eq_sub_iff_add_eq,← lin_add,sub_add_cancel]

theorem lin_real_smul (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : lin A (c • B) = c • lin A B := by
  have h : c • B = (c:ℂ) • B := by ext i j; simp [Complex.real_smul]
  rw [h,lin_smul,Complex.real_smul]

theorem swap_rows (A : Matrix (Fin n) (Fin n) ℂ) {i k : Fin n} (hik : i ≠ k) (P Q : Fin n → ℂ) :
    ((A.updateRow i P).updateRow k Q).det = - ((A.updateRow k P).updateRow i Q).det := by
  have he : (A.updateRow i P).updateRow k Q =
      ((A.updateRow k P).updateRow i Q).submatrix (Equiv.swap i k) id := by
    ext a b
    by_cases hi : a=i
    · subst a
      simp [hik,hik.symm]
    by_cases hk : a=k
    · subst a
      simp
    simp [hi,hk,Equiv.swap_apply_of_ne_of_ne hi hk]
  rw [he,det_permute,Equiv.Perm.sign_swap hik]
  simp

private def detRows (m : ℕ) : ContinuousMultilinearMap ℂ
    (fun _ : Fin m => Fin m → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun v : Fin m → Fin m → ℂ => (Matrix.of v).det)
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → Matrix (Fin n) (Fin n) ℂ} {x : E}

private theorem has_det
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => u y i j) x) :
    HasFDerivAt (fun y => (u y).det)
      ((((detRows n).restrictScalars ℝ).linearDeriv (fun i j => u x i j)).comp
        (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi
          (fun j => fderiv ℝ (fun y => u y i j) x)))) x := by
  have hv : HasFDerivAt (fun y i j => u y i j)
      (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi
        (fun j => fderiv ℝ (fun y => u y i j) x))) x :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => (ht i j).hasFDerivAt
  exact (((detRows n).restrictScalars ℝ).hasFDerivAt _).comp x hv

theorem contDiffAt_det (ht : ∀ i j, ContDiffAt ℝ 1 (fun y => u y i j) x) :
    ContDiffAt ℝ 1 (fun y => (u y).det) x := by
  have hv : ContDiffAt ℝ 1 (fun y i j => u y i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ht i j
  exact ((detRows n).restrictScalars ℝ).analyticAt.contDiffAt.comp x hv

theorem differentiableAt_det
    (ht : ∀ i j, DifferentiableAt ℝ (fun y => u y i j) x) :
    DifferentiableAt ℝ (fun y => (u y).det) x :=
  (has_det ht).differentiableAt

/-- Coordinate derivative without an invertibility assumption.
The domain need only be a real normed vector space. -/
theorem fderiv_det (ht : ∀ i j, DifferentiableAt ℝ (fun y => u y i j) x) (X : E) :
    fderiv ℝ (fun y => (u y).det) x X =
      lin (u x) (Matrix.of fun i j => fderiv ℝ (fun y => u y i j) x X) := by
  rw [(has_det ht).fderiv,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply]
  rfl


/-- The differential along an affine line, also at singular matrices. -/
theorem hasDerivAt_det_line (A B : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (A + t • B).det) (lin A B) 0 := by
  let u := fun t : ℝ => A + t • B
  have hf (i j) : HasDerivAt (fun y => u y i j) (B i j) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const (B i j)).const_add (A i j)
    simpa only [one_smul,u,Matrix.add_apply,Matrix.smul_apply] using h
  have ht (i j) := (hf i j).differentiableAt
  have hh := (differentiableAt_det (u:=u) ht).hasDerivAt
  have he : (Matrix.of fun i j => fderiv ℝ (fun y => u y i j) 0 1) = B := by
    ext i j
    exact (hf i j).deriv
  have h₀ : u 0 = A := by simp [u]
  rw [deriv, fderiv_det (u:=u) ht,he,h₀] at hh
  exact hh

theorem lin_star {A : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    star (lin A B) = lin A Bᴴ := by
  have h := (hasDerivAt_det_line A B).star
  have he : (fun t : ℝ => star (A + t • B).det) = fun t : ℝ => (A + t • Bᴴ).det := by
    funext t
    rw [← det_conjTranspose,conjTranspose_add,conjTranspose_smul,hA.eq,star_trivial]
  rw [he] at h
  exact h.unique (hasDerivAt_det_line _ _)

theorem lin_conj {A : Matrix (Fin n) (Fin n) ℂ} (B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    starRingEnd ℂ (lin A B) = lin A Bᴴ := lin_star B hA

/-- Differentiate from the right along a positive semidefinite ray.
At singular A the determinant at zero vanishes, so no inverse or strict
ellipticity of A enters. -/
theorem lin_nonneg {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (lin A B).re := by
  have ht := (hasDerivAt_det_line A B).tendsto_slope_zero_right
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h : 0 < (t:ℝ) := ht'
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,Complex.smul_re,smul_eq_mul,
    Complex.sub_re]
  refine mul_nonneg (inv_nonneg.mpr h.le) (sub_nonneg.mpr ?_)
  have htb : (t • B).PosSemidef := hB.smul h.le
  by_cases he : A.det = 0
  · rw [he,Complex.zero_re]
    exact (Complex.nonneg_iff.mp (hA.add htb).det_nonneg).1
  · exact det_mono_pos (hA.posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr he)))
      (le_add_of_nonneg_right htb.nonneg)
end MAKH.BT
