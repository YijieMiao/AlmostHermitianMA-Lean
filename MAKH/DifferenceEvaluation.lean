module

public import MAKH.DifferenceSlope
public import MAKH.DifferenceSchauder
public import MAKH.DifferenceCoefficientsHolder

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p v : V} {R t : ℝ} {α K B L M : ℝ≥0} {f : V → E} {S : Set V}

omit [InnerProductSpace ℝ V] in
/-- Evaluation of the lower-order terms by the total slope. -/
theorem holder_apply_neg {a : V → E →L[ℝ] ℝ}
    (ha : HolderOnWith K α a S) (hf : HolderOnWith L α f S)
    (hb : ∀ x ∈ S, ‖a x‖ ≤ B) (hm : ∀ x ∈ S, ‖f x‖ ≤ M) :
    HolderOnWith (K*M+B*L) α (fun x => -(a x (f x))) S := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have h₁ := ha.dist_le hx hy
  have h₂ := hf.dist_le hx hy
  rw [dist_eq_norm] at h₁ h₂
  rw [dist_neg_neg,dist_eq_norm]
  have hsplit : a x (f x) - a y (f y) = (a x - a y) (f x) + a y (f x - f y) := by
    rw [sub_apply,map_sub]
    abel
  rw [hsplit]
  have h₃ := ((a x - a y).le_opNorm (f x)).trans (mul_le_mul h₁ (hm _ hx)
    (norm_nonneg _) (by positivity))
  have h₄ := ((a y).le_opNorm (f x - f y)).trans (mul_le_mul (hb _ hy) h₂
    (norm_nonneg _) B.coe_nonneg)
  refine (norm_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq ?_)
  rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul]
  ring

theorem bound_difference (hf : ContDiffOn ℝ 1 f (ball p (3*R)))
    (hd : ∀ x ∈ ball p (3*R), ‖fderiv ℝ f x‖ ≤ M)
    (ht : 0 < t) (hr : ‖t • v‖ < R) (x : V) (hx : x ∈ ball p (2*R)) :
    ‖t⁻¹ • (f (x+t • v) - f x)‖ ≤ ↑(M * ‖v‖₊) := by
  have hR := (norm_nonneg _).trans_lt hr
  have hx' := (ball_subset_ball (by linarith : 2*R ≤ 3*R)) hx
  have h := (convex_ball p (3*R)).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (isOpen_ball.contDiffOn_iff.mp hf hz).differentiableAt_one)
    hd hx' (shift_ball hx hr)
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),NNReal.coe_mul,coe_nnNorm]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)

theorem slopeMean_holder {F : E → ℝ} {W : Set E}
    (hs : ∀ x ∈ W, ∀ y ∈ W, ∀ x' ∈ W, ∀ y' ∈ W,
      dist (slopeMean F x y) (slopeMean F x' y') ≤ K * max (dist x x') (dist y y'))
    (h : MapsTo f (ball p (3*R)) W) (hf : HolderOnWith L α f (ball p (3*R)))
    (hr : ‖t • v‖ < R) :
    HolderOnWith (K*L) α (fun x => slopeMean F (f x) (f (x+t • v))) (ball p (2*R)) := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hR := (norm_nonneg _).trans_lt hr
  have hsub : ball p (2*R) ⊆ ball p (3*R) := ball_subset_ball (by linarith)
  have hx' := shift_ball hx hr
  have hy' := shift_ball hy hr
  have hd := hf.dist_le hx' hy'
  rw [dist_add_right] at hd
  rw [NNReal.coe_mul,mul_assoc]
  exact (hs _ (h (hsub hx)) _ (h hx') _ (h (hsub hy)) _ (h hy')).trans
    (mul_le_mul_of_nonneg_left (max_le (hf.dist_le (hsub hx) (hsub hy)) hd) K.coe_nonneg)

end MAKH.Boot
