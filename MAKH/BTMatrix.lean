module

public import MAKH.BTDensity
public import MAKH.BTSmoothPSH
public import MAKH.CTWSolveLinear

@[expose] public section
noncomputable section
open Metric Filter Topology Set
open scoped ContDiff Matrix.Norms.L2Operator
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (J : E →L[ℝ] E) (v : Fin n → E) {u q : E → ℝ} {x : E}

theorem matrix_sub (hu : ContDiffAt ℝ 2 u x) (hq : ContDiffAt ℝ 2 q x) :
    matrix J v (fun y => u y - q y) x = matrix J v u x - matrix J v q x := by
  ext i j
  apply Complex.ext <;> simp only [matrix,Matrix.of_apply,Matrix.sub_apply,Complex.sub_re,Complex.sub_im,
    Chart.complexHessian_sub hu hq (differentiableAt_const J)]

theorem matrix_smul (u : E → ℝ) (t : ℝ) (x : E) :
    matrix J v (t • u) x = t • matrix J v u x := by
  ext i j
  apply Complex.ext <;> simp [matrix,CTW.complex_smul]

/-- All entries of the complex Hessian are affine in the path parameter. -/
theorem matrix_path (hu : ContDiffAt ℝ 2 u x) (hq : ContDiffAt ℝ 2 q x) (t : ℝ) :
    matrix J v (fun y => q y + t * (u y - q y)) x =
      matrix J v q x + t • (matrix J v u x - matrix J v q x) := by
  let w := fun y => q y + t * (u y - q y)
  have hw : ContDiffAt ℝ 2 w x := hq.add ((hu.sub hq).const_smul t)
  have he : (fun y => w y - q y) = t • (fun y => u y - q y) := by
    funext y
    simp only [w,Pi.smul_apply,smul_eq_mul]
    ring
  rw [add_comm,← sub_eq_iff_eq_add,← matrix_sub J v hw hq,he,matrix_smul,matrix_sub J v hu hq]

private theorem matrix_reg {m : WithTop ℕ∞} (hu : ContDiffAt ℝ (m+1+1) u x) :
    ContDiffAt ℝ m (matrix J v u) x := by
  have hD : ContDiffAt ℝ (m+1) (Chart.dc (fun _ => J) u) x :=
    ((hu.fderiv_right le_rfl).clm_comp contDiffAt_const).neg
  have hD' := hD.fderiv_right (m:=m) le_rfl
  have hs (X Y : E) : ContDiffAt ℝ m
      (fun y => Chart.ddc (fun _ => J) u y X Y) x :=
    ((hD'.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
      ((hD'.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hh (X Y : E) : ContDiffAt ℝ m
      (fun y => Chart.complexHessian (fun _ => J) u y X Y) x :=
    (((hs X Y).add (hs (J X) (J Y))).div_const _).div_const _
  have hentry (i j : Fin n) : ContDiffAt ℝ m (fun y => matrix J v u y i j) x := by
    convert (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hh (v i) (J (v j)))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (hh (v i) (v j))).mul
        (contDiffAt_const (c:=Complex.I))) using 1
    funext y
    exact (Complex.re_add_im (matrix J v u y i j)).symm
  have he : matrix J v u =
      fun y => ∑ i, ∑ j, (matrix J v u y i j) • Matrix.single i j (1:ℂ) := by
    funext y
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [he]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hentry i j).smul contDiffAt_const

theorem matrix_contDiffAt (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (matrix J v u) x :=
  matrix_reg J v (hu.of_le (by simp))

theorem matrix_continuousOn {K : Set E} (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) :
    ContinuousOn (matrix J v u) K := by
  intro x hx
  exact (matrix_reg (m:=0) J v (hu x hx)).continuousAt.continuousWithinAt

end MAKH.BT
