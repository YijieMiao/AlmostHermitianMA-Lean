module

public import MAKH.CTWPathCompact

@[expose] public section

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace MAKH.CTW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convert an oscillation estimate of any order to a pointwise bound
using only a bound for the values. Apply the induction hypothesis to
the finite difference of the function, then compare the resulting
difference of derivatives to the derivative at the centre. -/
theorem center_derivative_bound (k : ℕ) (x : E) {r A B : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, (∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ closedBall x r, ‖f y‖ ≤ A) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ ≤ B) →
      ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  induction k generalizing r A B with
  | zero =>
    exact ⟨A,hA,fun f _ hf _ ↦ by rw [norm_iteratedFDeriv_zero]; exact hf _ (mem_closedBall_self hr.le)⟩
  | succ k ih =>
    let s := r/2
    have hs : 0 < s := half_pos hr
    obtain ⟨C,hC,hc⟩ := ih (r := s) (A := A+A) (B := B*r) hs (by positivity) (by positivity)
    refine ⟨(C+B*s)/s,by positivity,fun f hf hu ho ↦ ?_⟩
    let g := iteratedFDeriv ℝ k f
    have hg (y : E) (hy : y ∈ closedBall x r) : DifferentiableAt ℝ g y :=
      (hf y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
    have hosc (y : E) (hy : y ∈ closedBall x r) (z : E) (hz : z ∈ closedBall x r) :
        ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ B := by
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) F
      let a := fderiv ℝ g y
      let b := fderiv ℝ g z
      exact (dist_eq_norm a b).symm.le.trans ((L.symm.isometry.dist_eq a b).ge.trans
        ((dist_eq_norm (L.symm a) (L.symm b)).le.trans (ho y hy z hz)))
    rw [← norm_fderiv_iteratedFDeriv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let d := s • v
    have hd : ‖d‖ = s := by rw [show d = s • v from rfl,norm_smul,hv,mul_one,Real.norm_of_nonneg hs.le]
    have sub : closedBall x s ⊆ closedBall x r := closedBall_subset_closedBall (half_le_self hr.le)
    have ht (y : E) (hy : y ∈ closedBall x s) : y+d ∈ closedBall x r := by
      rw [mem_closedBall]
      apply (dist_triangle (y+d) y x).trans
      rw [dist_eq_norm,add_sub_cancel_left,hd]
      exact (add_le_add le_rfl (mem_closedBall.mp hy)).trans_eq (add_halves _)
    let w := (fun y ↦ f (y+d)) - f
    have hw (y : E) (hy : y ∈ closedBall x s) : ContDiffAt ℝ ∞ (fun y ↦ f (y+d)) y :=
      (hf _ (ht _ hy)).comp y (contDiffAt_id.add contDiffAt_const)
    have hid (y : E) (hy : y ∈ closedBall x s) :
        iteratedFDeriv ℝ k w y = g (y+d) - g y := by
      rw [show w = (fun y ↦ f (y+d)) - f from rfl,
        iteratedFDeriv_sub_apply ((hw y hy).of_le (by simp))
          ((hf y (sub hy)).of_le (by simp)),iteratedFDeriv_comp_add_right]
    have hx := mem_closedBall_self (x := x) hs.le
    have hm : ‖g (x+d) - g x‖ ≤ C := by
      rw [← hid x hx]
      refine hc w (fun y hy ↦ (hw y hy).sub (hf y (sub hy)))
        (fun y hy ↦ (norm_sub_le _ _).trans (add_le_add (hu _ (ht y hy)) (hu _ (sub hy)))) ?_
      intro y hy z hz
      rw [hid y hy,hid z hz]
      let a := (fun p ↦ g (p+d)) - g
      have had (p : E) (hp : p ∈ closedBall x s) :
          DifferentiableAt ℝ (fun p ↦ g (p+d)) p :=
        (hg _ (ht p hp)).comp p (differentiableAt_id.add (differentiableAt_const d))
      have ha (p : E) (hp : p ∈ closedBall x s) : ‖fderiv ℝ a p‖ ≤ B := by
        unfold a
        rw [fderiv_sub (had p hp) (hg p (sub hp)),fderiv_comp_add_right]
        exact hosc _ (ht _ hp) _ (sub hp)
      have hh : ‖y-z‖ ≤ r := by
        rw [← dist_eq_norm]
        exact (dist_triangle y x z).trans ((add_le_add (mem_closedBall.mp hy)
          (by rw [dist_comm]; exact mem_closedBall.mp hz : dist x z ≤ s)).trans_eq (add_halves _))
      exact ((convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le
        (fun p hp ↦ (had p hp).sub (hg p (sub hp))) ha hz hy).trans
          (mul_le_mul_of_nonneg_left hh hB)
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      hg (fun y hy ↦ hosc y hy x (sub hx)) (sub hx) (ht x hx)
    rw [add_sub_cancel_left,hd] at h
    have he := norm_sub_norm_le (fderiv ℝ g x d) (g (x+d) - g x)
    rw [norm_sub_rev (fderiv ℝ g x d)] at he
    have hb : ‖fderiv ℝ g x d‖ ≤ C + B*s := by linarith only [h,he,hm]
    change ‖fderiv ℝ g x v‖ ≤ _
    rw [le_div_iff₀ hs,mul_comm]
    simpa only [d,map_smul,norm_smul,Real.norm_of_nonneg hs.le] using hb

end MAKH.CTW
