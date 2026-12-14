module

public import MAKH.DifferenceQuotient

@[expose] public section
noncomputable section
open MAKH.Chart Filter Topology Metric Set TauCeti.PDE
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p v x : E} {t R : ℝ} {u : E → ℝ} {α N : ℝ≥0}

/-- A translated smaller ball remains in the open domain. -/
theorem shift_ball (hx : x ∈ ball p (2*R)) (ht : ‖t • v‖ < R) :
    x + t • v ∈ ball p (3*R) := by
  have h := dist_triangle (x+t • v) x p
  rw [dist_eq_norm (x+t • v) x, add_sub_cancel_left] at h
  exact mem_ball.mpr (by linarith [mem_ball.mp hx])

/-- There is a uniform bound on the difference quotient, by the mean
value inequality on a compact subset of the original open ball. -/
theorem quotient_bound [FiniteDimensional ℝ E] (v : E)
    (hR : 0 < R) (hu : ContDiffOn ℝ 2 u (ball p (3*R))) :
    ∃ M : ℝ≥0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ ball p (2*R), |quotient u v t x| ≤ M := by
  have hc : closedBall p (5*R/2) ⊆ ball p (3*R) := closedBall_subset_ball (by linarith)
  obtain ⟨K,hK⟩ := ((hu.mono hc).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K * ‖v‖₊,?_⟩
  have ht : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => ‖t • v‖) := (continuous_id.smul continuous_const).norm
    simpa using (h.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (half_pos hR))]
    with t ht' ht'' x hx
  have htp : 0 < t := ht'
  have h : dist (x + t • v) x = ‖t • v‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hx' : x ∈ closedBall p (5*R/2) := mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have hy' : x + t • v ∈ closedBall p (5*R/2) :=
    mem_closedBall.mpr (by linarith [dist_triangle (x+t • v) x p,mem_ball.mp hx,
      show ‖t • v‖ < R/2 from ht''])
  have hbound := hK.dist_le_mul _ hy' _ hx'
  rw [Real.dist_eq,h,norm_smul,Real.norm_of_nonneg htp.le] at hbound
  rw [quotient,abs_mul,abs_of_pos (inv_pos.mpr htp),NNReal.coe_mul,coe_nnNorm]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr htp.le)).trans_eq (by field_simp)

end MAKH.Boot
