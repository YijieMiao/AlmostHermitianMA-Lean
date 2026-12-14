module

public import MAKH.DifferenceQuotient
public import TauCeti.Analysis.Holder.Interpolation

@[expose] public section
noncomputable section
open MAKH.Chart Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v x : E} {t R : ℝ} {u : E → ℝ} {α N : ℝ≥0}

/-- Uniform Hessian Hölder seminorm and a bound for the function
control the full jet up to the boundary of the *smaller* closed ball.
Interpolate at its centre and integrate along each radius. -/
theorem bounded_jets (p : E) {R : ℝ} (hR : 0 < R) (D α M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E → ℝ,
      ContDiffOn ℝ 2 w (ball p (2*R)) →
      (∀ x ∈ ball p (2*R), |w x| ≤ M) →
      HolderOnWith D α (iteratedFDeriv ℝ 2 w) (closedBall p R) →
      ∀ x ∈ closedBall p R, JetBound C w x := by
  let P := (M:ℝ) / R + D * R ^ (1 + (α:ℝ))
  let H := 2*(M:ℝ)/(R/2)^2 + 3*D*(R/2)^(α:ℝ) + D*R^(α:ℝ)
  have hP : 0 ≤ P := by unfold P; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  let C := max (M:ℝ) (max H (H*R+P))
  have hsub : closedBall p R ⊆ ball p (2*R) := closedBall_subset_ball (by linarith)
  refine ⟨C,M.coe_nonneg.trans (le_max_left _ _),?_⟩
  intro w hs hb hh
  have hm (x) (hx : x ∈ closedBall p R) : ‖w x‖ ≤ M :=
    (Real.norm_eq_abs _).trans_le (hb x (hsub hx))
  have h₁ := HolderOnWith.norm_fderiv_le_of_contDiffOn isOpen_ball hs hsub hh hm hR
    (show closedBall p R ⊆ closedBall p R from subset_rfl)
  have h₂ := HolderOnWith.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hs hsub hh hm (half_pos hR)
    (show closedBall p (2 * (R/2)) ⊆ closedBall p R by rw [mul_div_cancel₀ R two_ne_zero])
  have he (x) (hx : x ∈ closedBall p R) : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ H := by
    have h := hh.dist_le hx (mem_closedBall_self hR.le)
    rw [dist_eq_norm] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_closedBall.mp hx) α.coe_nonneg) D.coe_nonneg)
    have hnorm : ‖iteratedFDeriv ℝ 2 w x‖ ≤ H :=
      (norm_le_norm_sub_add _ _).trans ((add_le_add h' h₂).trans_eq (add_comm _ _))
    rwa [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hnorm
  intro x hx
  refine ⟨(hm x hx).trans (le_max_left _ _),?_,
    (he x hx).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hd := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le
    (f:=fderiv ℝ w)
    (fun y hy => ((hs.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).fderiv_right
      (m:=1) le_rfl).differentiableAt_one) he (mem_closedBall_self hR.le) hx
  have hr : ‖x-p‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hx
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add (hd.trans (mul_le_mul_of_nonneg_left hr hH)) h₁).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

end MAKH.Boot
