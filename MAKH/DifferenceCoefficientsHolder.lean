module

public import MAKH.SharpLinear

@[expose] public section
noncomputable section
open Metric Set
open scoped NNReal ContDiff
namespace MAKH.Boot

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p v : X} {R t : ℝ} {α K : ℝ≥0} {f : X → Y}

/-- A vector-valued directional difference quotient has the Hölder
constant of the derivative times the norm of the direction. The bound
does not deteriorate when the step tends to zero. -/
theorem holder_difference (hf : ContDiffOn ℝ 1 f (ball p (3*R)))
    (hd : HolderOnWith K α (fderiv ℝ f) (ball p (3*R)))
    (ht : 0 < t) (hr : ‖t • v‖ < R) :
    HolderOnWith (K * ‖v‖₊) α (fun x => t⁻¹ • (f (x + t • v) - f x)) (ball p (2*R)) := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  let S := closedBall (0:X) ‖t • v‖
  have hmem (a : X) (ha : a ∈ ball p (2*R)) (z : X) (hz : z ∈ S) :
      a + z ∈ ball p (3*R) := by
    have h := dist_triangle (a+z) a p
    rw [dist_eq_norm (a+z) a,add_sub_cancel_left] at h
    exact mem_ball.mpr (by linarith [mem_ball.mp ha,mem_closedBall_zero_iff.mp hz])
  have hD (a : X) (ha : a ∈ ball p (2*R)) (z : X) (hz : z ∈ S) :
      HasFDerivAt (fun w => f (a+w)) (fderiv ℝ f (a+z)) z := by
    have H := (isOpen_ball.contDiffOn_iff.mp hf (hmem a ha z hz)).differentiableAt (by simp)
    exact H.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).const_add a)
  have hnorm (z : X) (hz : z ∈ S) :
      ‖fderiv ℝ f (x+z) - fderiv ℝ f (y+z)‖ ≤ (K:ℝ) * dist x y ^ (α:ℝ) := by
    rw [← dist_eq_norm]
    simpa only [dist_add_right] using hd.dist_le (hmem x hx z hz) (hmem y hy z hz)
  have hb := (convex_closedBall (0:X) ‖t • v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hD x hx z hz).sub (hD y hy z hz)).hasFDerivWithinAt)
    hnorm (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  simp only [Pi.sub_apply,add_zero,sub_zero,norm_smul,Real.norm_of_nonneg ht.le] at hb
  rw [dist_eq_norm,← smul_sub,norm_smul,sub_sub_sub_comm,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
    NNReal.coe_mul,coe_nnNorm]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)

end MAKH.Boot
