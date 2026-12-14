module

public import MAKH.BTLineSubmean
public import MAKH.MollifyKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

set_option maxHeartbeats 600000

private theorem spin_eq (hJ : ∀ X, J (J X) = -X) (a : Circle) (X : E) :
    ‖spin J a X‖^2 + ‖J (spin J a X)‖^2 = ‖X‖^2 + ‖J X‖^2 := by
  have h := a.normSq_coe
  rw [Complex.normSq_apply] at h
  simp only [spin,map_add,map_smul,hJ,← real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_neg_left,inner_neg_right]
  linear_combination (inner ℝ X X + inner ℝ (J X) (J X)) * h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth positive kernel built from the J-invariant quadratic form
‖x‖² + ‖Jx‖², also valid when J is not orthogonal. -/
theorem spin_kernel (hJ : ∀ X, J (J X) = -X) (hr : 0 < r) :
    ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ y, 0 ≤ k y) ∧
      (∫ y, k y) = 1 ∧ (∀ y, k y ≠ 0 → ‖y‖ + ‖J y‖ < r) ∧
      ∀ (a : Circle) y, k (spin J a y) = k y := by
  let b : ContDiffBump (0:ℝ) := ⟨r^2/4,r^2/2,by positivity,by nlinarith⟩
  let g := fun y => b (‖y‖^2 + ‖J y‖^2)
  have hg : ContDiff ℝ ∞ g := b.contDiff.comp
    ((contDiff_id.norm_sq ℝ).add (J.contDiff.norm_sq ℝ))
  have hs (y) (hy : g y ≠ 0) : ‖y‖ + ‖J y‖ < r := by
    have h₁ : ‖y‖^2 + ‖J y‖^2 ∈ Function.support b := hy
    rw [b.support_eq,mem_ball,dist_zero_right,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at h₁
    change ‖y‖^2 + ‖J y‖^2 < r^2 / 2 at h₁
    nlinarith [sq_nonneg (‖y‖ - ‖J y‖),norm_nonneg y,norm_nonneg (J y)]
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) r)
    exact fun y hy => mem_closedBall_zero_iff.mpr
      ((le_add_of_nonneg_right (norm_nonneg (J y))).trans (hs y hy).le)
  have h₀ : 0 ≤ g := fun _ => b.nonneg
  have h₁ : 0 < ∫ y, g y :=
    integral_pos_of_integrable_nonneg_ne_zero hg.continuous
      (hg.continuous.integrable_of_hasCompactSupport hc) h₀
      (show g 0 ≠ 0 by simp [g,b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)])
  let m := (∫ y, g y)⁻¹
  refine ⟨fun y => m * g y,contDiff_const.mul hg,hc.mul_left,
    fun y => mul_nonneg (inv_nonneg.mpr h₁.le) (h₀ y),?_,?_,?_⟩
  · rw [integral_const_mul,inv_mul_cancel₀ h₁.ne']
  · exact fun y hy => hs y (right_ne_zero_of_mul hy)
  · intro a y
    simp only [g,spin_eq hJ]

/-- Invariance of volume under a complex unit scalar.  The Jacobian is
fixed by integrating the normalized invariant kernel itself. -/
theorem spin_integral (hJ : ∀ X, J (J X) = -X) (a : Circle) (f : E → ℝ) :
    (∫ y, f (spin J a y)) = ∫ y, f y := by
  let A : E ≃ₗ[ℝ] E :=
    { toFun := spin J a
      invFun := spin J (a⁻¹ : Circle)
      map_add' := by intro x y; simp [spin,smul_add]; abel
      map_smul' := by intro t X; exact spin_smul _ _ _ _
      left_inv := by intro X; rw [← spin_mul hJ,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,spin_one]
      right_inv := by intro X; rw [← spin_mul hJ,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,spin_one] }
  have he := (A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding)
  have hdet := (LinearEquiv.isUnit_det' A).ne_zero
  let d := ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹|
  have hd (g : E → ℝ) : (∫ y, g (spin J a y)) = d.toReal * ∫ y, g y := by
    have hm : MeasurableEmbedding (A : E →ₗ[ℝ] E) := he
    change (∫ y, g ((A : E →ₗ[ℝ] E) y)) = _
    rw [← hm.integral_map,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      integral_smul_measure]
    rfl
  obtain ⟨k,_,_,_,hk,_,hki⟩ := spin_kernel hJ zero_lt_one
  have hu := hd k
  simp only [hki,hk,mul_one] at hu
  rw [hd,← hu,one_mul]

end MAKH.BT
