module
public import MAKH.AccelJet

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace MAKH.Accel
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential may be evaluated at a third point. The mixed error
retains one full factor of the length of the displacement. -/
theorem mixed_taylor {f : V → E} {K : Set V} (hc : IsCompact K) (hv : Convex ℝ K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K,
      ‖fderiv ℝ f z‖ ≤ C ∧ ‖f y - f x‖ ≤ C * ‖y-x‖ ∧
      ‖f y - f x - fderiv ℝ f z (y-x)‖ ≤ C * max ‖y-z‖ ‖x-z‖ * ‖y-x‖ := by
  let D := fderiv ℝ f
  have hd (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ D x := (hf x hx).fderiv_right (by simp)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn D K from fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ D)
    (show ContinuousOn (fderiv ℝ D) K from fun x hx =>
      ((hd x hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  let C := max 1 (max A B)
  have hp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hb (x) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ C :=
    (hA x hx).trans ((le_max_left A B).trans (le_max_right _ _))
  refine ⟨C,hp,?_⟩
  intro x hx y hy z hz
  refine ⟨hb z hz,hv.norm_image_sub_le_of_norm_fderiv_le
    (fun p h => (hf p h).differentiableAt (by simp)) hb hx hy,?_⟩
  let r := max ‖y-z‖ ‖x-z‖
  let R := fun u => f u - D z u
  have hR (p) (h : p ∈ K) : HasFDerivAt R (D p - D z) p :=
    ((hf p h).differentiableAt (by simp)).hasFDerivAt.sub (D z).hasFDerivAt
  have hbd (p) (h : p ∈ K ∩ closedBall z r) : ‖fderiv ℝ R p‖ ≤ C*r := by
    rw [(hR p h.1).fderiv]
    exact (hv.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hd q hq).differentiableAt (by simp)) hB hz h.1).trans
      (mul_le_mul ((le_max_right A B).trans (le_max_right _ _))
        (by simpa [dist_eq_norm] using (mem_closedBall.mp h.2)) (norm_nonneg _) hp.le)
  have ht := (hv.inter (convex_closedBall z r)).norm_image_sub_le_of_norm_fderiv_le
    (fun p (h : p ∈ K ∩ closedBall z r) => (hR p h.1).differentiableAt) hbd
    (show x ∈ K ∩ closedBall z r from ⟨hx,mem_closedBall.mpr (by rw [dist_eq_norm];exact le_max_right _ _)⟩)
    (show y ∈ K ∩ closedBall z r from ⟨hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact le_max_left _ _)⟩)
  have he : R y - R x = f y - f x - fderiv ℝ f z (y-x) := by
    unfold R D;rw [map_sub];abel
  rwa [he] at ht

end MAKH.Accel
