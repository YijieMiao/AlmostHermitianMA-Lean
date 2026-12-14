module

public import MAKH.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Aligning two orthogonal complex structures

A pair of reflections rotates one unit vector to the other while
fixing their common orthogonal complement. Iterating it for the
imaginary members of a unitary basis preserves all previously paired
vectors, including the designated real direction.
-/

noncomputable section

open Module Submodule
open scoped RealInnerProductSpace
namespace MAKH.TwoPoint
open MAKH.Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

private theorem reflect_near {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (x : E) (hx : ‖x‖ ≤ 1) :
    ‖(ℝ ∙ v).reflection x - (ℝ ∙ u).reflection x‖ ≤ 4 * ‖v-u‖ := by
  have hp : ‖⟪v,x⟫ • v - ⟪u,x⟫ • u‖ ≤ 2 * ‖v-u‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (⟪u,x⟫ • v) _).trans
    rw [← sub_smul,← smul_sub,← inner_sub_left,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,hv,mul_one]
    have h₁ := (abs_real_inner_le_norm (v-u) x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)
    have h₂ := abs_real_inner_le_norm u x
    rw [hu,one_mul] at h₂
    linarith [mul_le_of_le_one_left (norm_nonneg (v-u)) (h₂.trans hx)]
  rw [reflection_apply,reflection_apply,starProjection_unit_singleton ℝ hv,
      starProjection_unit_singleton ℝ hu,sub_sub_sub_cancel_right,
      ← smul_sub,two_smul]
  exact (norm_add_le _ _).trans (by linarith)

private theorem normalize_mid {u v : E} (hu : ‖u‖ = 1) (h : u+v ≠ 0) :
    ‖‖u+v‖⁻¹ • (u+v)-u‖ ≤ ‖u-v‖ := by
  let w := u+v
  let z := ‖w‖⁻¹ • w
  have hz : ‖z‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) h
  have he : ‖w‖ • z = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have h₁ : ‖z-(1/2:ℝ) • w‖ = |‖u‖-‖(1/2:ℝ) • w‖| := by
    conv => lhs; rw [← he]
    rw [show z-(1/2:ℝ) • ‖w‖ • z = (1-1/2*‖w‖) • z by module,
      norm_smul,hz,mul_one,Real.norm_eq_abs,
      norm_smul,hu,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h₂ : ‖u-(1/2:ℝ) • w‖ = (1/2:ℝ)*‖u-v‖ := by
    rw [show u-(1/2:ℝ) • w = (1/2:ℝ) • (u-v) by unfold w; module,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (norm_sub_le_norm_sub_add_norm_sub z ((1/2:ℝ) • w) u).trans
  rw [h₁,norm_sub_rev _ u]
  linarith [abs_norm_sub_norm_le u ((1/2:ℝ) • w)]

/-- A quantitative two-vector rotation, including antipodal vectors. -/
theorem rotate_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R u = v ∧
      (∀ y, ⟪u,y⟫ = 0 → ⟪v,y⟫ = 0 → R y = y) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖R x - x‖ ≤ 4 * ‖u-v‖ := by
  let R := (ℝ ∙ u).reflection.trans (ℝ ∙ (u+v)).reflection
  refine ⟨R,?_,?_,?_⟩
  · have he := reflection_sub (v := u) (w := -v) (by rw [hu,norm_neg,hv])
    rw [sub_neg_eq_add,reflection_orthogonal_apply,neg_inj] at he
    exact (congrArg (ℝ ∙ (u+v)).reflection
      (reflection_mem_subspace_eq_self (mem_span_singleton_self (R:=ℝ) u))).trans he
  · intro y hy hz
    change (ℝ ∙ (u+v)).reflection ((ℝ ∙ u).reflection y) = _
    simp [reflection_singleton_apply,inner_add_left,hy,hz]
  · intro x hx
    by_cases h : u+v = 0
    · have he : v = -u := eq_neg_of_add_eq_zero_right h
      rw [he,sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu]
      exact (norm_sub_le _ _).trans (by rw [R.norm_map]; norm_num; linarith)
    let y := (ℝ ∙ u).reflection x
    have hz : ‖‖u+v‖⁻¹ • (u+v)‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) h
    have h₁ := reflect_near hu hz y
      (by simpa only [y,LinearIsometryEquiv.norm_map] using hx)
    have aux (S T : Submodule ℝ E) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection] (he : S = T) : S.reflection y = T.reflection y := by subst T; rfl
    rw [aux _ _ (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h))) (u+v)),
      show (ℝ ∙ u).reflection y = x from reflection_reflection _ _] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (normalize_mid hu h) (by norm_num))

end MAKH.TwoPoint
