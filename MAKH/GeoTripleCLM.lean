module

public import MAKH.GeoTriple

@[expose] public section

noncomputable section
namespace MAKH.GeoPath
open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weak derivatives of the finitely many real matrix entries determine
the operator-norm derivative, also for a restricted real parameter. -/
theorem clm_derivative_of_inner [FiniteDimensional ℝ E]
    {A D : ℝ → E →L[ℝ] E} {s : Set ℝ} {t : ℝ}
    (h : ∀ X Y : E, HasDerivWithinAt (fun u => inner ℝ (A u X) Y)
      (inner ℝ (D t X) Y) s t) :
    HasDerivWithinAt A (D t) s t := by
  let e := stdOrthonormalBasis ℝ E
  let R := fun i j => (innerSL ℝ (e i)).smulRight (e j)
  have he (B : E →L[ℝ] E) :
      (∑ i, ∑ j, inner ℝ (B (e i)) (e j) • R i j) = B := by
    ext X
    simp only [_root_.sum_apply,_root_.smul_apply,R,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]
    calc
      _ = ∑ i, ⟪e i, X⟫ • B (e i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [← e.sum_repr' (B (e i)),Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [real_inner_comm (B (e i)) (e j),smul_comm]
      _ = B X := by simpa only [map_sum,map_smul] using congrArg B (e.sum_repr' X)
  have hd : HasDerivWithinAt (fun u => ∑ i, ∑ j, inner ℝ (A u (e i)) (e j) • R i j)
      (∑ i, ∑ j, inner ℝ (D t (e i)) (e j) • R i j) s t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (h (e i) (e j)).smul_const (R i j)
  simpa only [he] using hd

/-- The operator norm is controlled by all pairings on the two unit balls. -/
theorem clm_norm_of_inner {B : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X Y : E, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖inner ℝ (B X) Y‖ ≤ C) : ‖B‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro X hX
  by_cases hz : B X = 0
  · simpa only [hz,norm_zero] using hC
  have hn := norm_pos_iff.mpr hz
  have h1 : ‖‖B X‖⁻¹ • B X‖ ≤ 1 := by simp [norm_smul,hn.ne']
  have hh := h X _ hX.le h1
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖B X‖⁻¹ * ‖B X‖ ^ 2 = ‖B X‖ by field_simp,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

end MAKH.GeoPath
