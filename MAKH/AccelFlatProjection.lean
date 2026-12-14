module
public import MAKH.AccelFlatBasis
@[expose] public section
noncomputable section
open Set Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
namespace MAKH.Flat
variable {n : ℕ}
local notation "Iₙ" => Fin n ⊕ Fin n
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
set_option maxHeartbeats 1300000

private theorem real_quad (f : Vₙ → ℝ) (x : Vₙ) (a : Iₙ → ℝ) :
    a ⬝ᵥ Frozen.hessian e₀ f x *ᵥ a =
      Hess f x (∑ i, a i • e₀ i) (∑ i, a i • e₀ i) := by
  simp only [Hess,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
  simp only [dotProduct,mulVec,Frozen.hessian,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_comm]

private theorem projected_quad (f : Cover n → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Vₙ) (X : Cover n) :
    let a := fun i => ((splitFrame n *ᵥ torusVector X) i).re
    a ⬝ᵥ Frozen.hessian e₀ (f ∘ splitCoordinates n) x *ᵥ a =
      (1/2:ℝ) * Hess f (splitCoordinates n x) X X := by
  intro a
  have hs : (∑ i, a i • e₀ i) = splitRoot • (splitCoordinates n).symm X := by
    rw [show a = _ from splitFrame_vector X]
    exact (e₀).sum_repr (splitRoot • (splitCoordinates n).symm X)
  have hq (Y : Vₙ) : Hess (f ∘ splitCoordinates n) x Y Y =
      Hess f (splitCoordinates n x) (splitCoordinates n Y) (splitCoordinates n Y) := by
    simpa only [zero_add,ContinuousLinearEquiv.coe_coe,Function.comp_def] using
      affine_Hess hf (splitCoordinates n).toContinuousLinearMap 0 x Y Y
  rw [real_quad,hs,hq,map_smul,(splitCoordinates n).apply_symm_apply,
    map_smul,smul_eq_mul,map_smul,_root_.smul_apply,smul_eq_mul,← mul_assoc,
    splitRoot,Real.mul_self_sqrt (by norm_num)]

private theorem background_quad (X : Cover n) :
    background X (complexJ n X) = 2 * (star (torusVector X) ⬝ᵥ torusVector X).re := by
  rw [background,torusPair,dotProduct,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexJ_apply,Pi.star_apply,torusVector_apply,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The exact matrix for every smooth potential on the product, including
mixed derivatives. Its real quadratic evaluation is half the form on (X,JX). -/
theorem split_projection {φ : Torus n → ℝ} (hφ : ContDiff ℝ 2 (φ ∘ project))
    (x : Vₙ) (X : Cover n) :
    let A := 1+Frozen.project (splitFrame n) (Frozen.hessian e₀ (φ ∘ project ∘ splitCoordinates n) x)
    omega φ (project (splitCoordinates n x)) X (complexJ n X) =
      2 * (star (torusVector X) ⬝ᵥ A *ᵥ torusVector X).re := by
  intro A
  let y := splitCoordinates n x
  let J := complexJ n
  have hv : ContDiff ℝ 2 (inChart φ (project y)) := by
    rw [inChart_project]
    exact hφ.comp (contDiff_const.add contDiff_id)
  have ht (Y : Cover n) :
      Hess (inChart φ (project y)) 0 Y Y = Hess (φ ∘ project) y Y Y := by
    rw [inChart_project]
    simpa only [ContinuousLinearMap.id_apply,add_zero] using
      affine_Hess hφ (ContinuousLinearMap.id ℝ (Cover n)) y 0 Y Y
  have hp := Chart.real_projection (Γ:=0) (J:=fun _ => J) (fun _ _ => rfl) complexJ_sq
    (hv.contDiffAt (x:=0)) (differentiableAt_const _) background X
  simp [Chart.realHessian,Chart.drift,Chart.covJ] at hp
  change 2 * omega φ (project y) X (J X) =
    2 * background X (J X) + Hess (inChart φ (project y)) 0 X X +
      Hess (inChart φ (project y)) 0 (J X) (J X) at hp
  rw [ht,ht,background_quad] at hp
  unfold A
  rw [add_mulVec,one_mulVec,dotProduct_add,Complex.add_re,Frozen.project_frame_identity]
  dsimp only
  erw [← torusVector_J,projected_quad _ hφ,projected_quad _ hφ]
  unfold J y at hp
  linarith only [hp]

end MAKH.Flat
