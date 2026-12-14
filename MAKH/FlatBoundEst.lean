module

public import MAKH.FlatBoundPeriod

@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace MAKH.Flat

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : Torus n → ℝ}
set_option maxHeartbeats 1200000

/-- For each point on the cover choose a nearby lift of one fixed maximum
on the torus. Its gradient vanishes, so only the Hessian is needed. -/
theorem lift_gradient (e : V ≃L[ℝ] Cover n)
    (hφ : ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ) {H : ℝ}
    (hd : ∀ z, ‖Jet.d2 (φ ∘ project ∘ e) z‖ ≤ H) (x : V) :
    ‖fderiv ℝ (φ ∘ project ∘ e) x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * H := by
  let u := φ ∘ project ∘ e
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuous.continuousOn
  let a := sectionVec (p - project (e x))
  let y := x + e.symm a
  have he : project (e y) = p := by
    simp only [y,map_add,project_add,ContinuousLinearEquiv.apply_symm_apply,a,project_section]
    abel
  have hm : IsLocalMax u y := by
    apply Eventually.of_forall
    intro z
    change φ (project (e z)) ≤ φ (project (e y))
    rw [he]
    exact hp (mem_univ _)
  have hh : Differentiable ℝ (fderiv ℝ u) :=
    ((lift_smooth_flat e hφ).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have hb := (convex_univ (𝕜:=ℝ) (E:=V)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hh z) (fun z _ => hd z) (mem_univ y) (mem_univ x)
  rw [hm.fderiv_eq_zero,sub_zero,norm_sub_rev,show y = x + e.symm a from rfl,
    add_sub_cancel_left,mul_comm H] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((e.symm.toContinuousLinearMap.le_opNorm a).trans
      (mul_le_of_le_one_right (norm_nonneg _) (section_bound_flat _)))
    ((norm_nonneg (Jet.d2 (φ ∘ project ∘ e) x)).trans (hd x)))

theorem hessSize_bound {A : Cover n →L[ℝ] Cover n →L[ℝ] ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ k l : Fin n × Bool, |A (axis k) (axis l)| ≤ C) :
    hessSize A ≤ n * C := by
  rw [hessSize,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun l _ => sq_le_sq.mpr
      ((hA k l).trans (le_abs_self _))))).trans ?_
  simp
  nlinarith

/-- The two inverse-metric factors in the torus Hessian norm yield
the coefficient n instead of the real dimension 2n. -/
theorem lift_hessSup (e : V ≃L[ℝ] Cover n)
    (hφ : ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ z, ‖Jet.d2 (φ ∘ project ∘ e) z‖ ≤ H) :
    hessSup φ ≤ n * ‖e.symm.toContinuousLinearMap‖^2 * H := by
  let u := φ ∘ project ∘ e
  have hs : ContDiff ℝ 2 u := (lift_smooth_flat e hφ).of_le (by simp)
  let L := e.symm.toContinuousLinearMap
  have hb (k : Fin n × Bool) : ‖L (axis k)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => axis_bound i k))
  have he : (fun w => u (0+L w)) = φ ∘ project := by
    funext w
    simp [u,L]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩
  change hessSize (Hess (inChart φ p) 0) ≤ _
  rw [← project_section p,hess_under_cover hφ,← he,mul_assoc]
  apply hessSize_bound (by positivity)
  intro k l
  rw [affine_Hess hs,← Real.norm_eq_abs]
  let A := Hess u (0 + L (sectionVec p))
  have ha : ‖A‖ ≤ H := hd _
  exact ((A (L (axis k))).le_opNorm _).trans
    ((mul_le_mul ((A.le_opNorm _).trans (mul_le_mul ha (hb k) (norm_nonneg _) hH))
      (hb l) (norm_nonneg _) (by positivity)).trans_eq (by unfold L; ring))
end MAKH.Flat
