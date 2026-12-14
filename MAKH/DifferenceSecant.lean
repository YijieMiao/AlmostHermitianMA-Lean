module

public import MAKH.CTWRealPDE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {S : Set E} {x y : E}

/-- The mean of the total derivative along a segment in the space
of jets. The integral is over real linear functionals. -/
def slopeMean (F : E → ℝ) (x y : E) : E →L[ℝ] ℝ :=
  ∫ t in (0:ℝ)..1, fderiv ℝ F (x + t • (y - x))

theorem slopeMean_self (F : E → ℝ) (x : E) : slopeMean F x x = fderiv ℝ F x := by
  simp [slopeMean]

private theorem on_segment (hs : Convex ℝ S)
    (hc : ContinuousOn (fderiv ℝ F) S) (hx : x ∈ S) (hy : y ∈ S) :
    ContinuousOn (fun t : ℝ => fderiv ℝ F (x + t • (y-x))) (Icc 0 1) :=
  hc.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
    fun _ ht => hs.add_smul_sub_mem hx hy ht

theorem slopeMean_apply (hs : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hc : ContinuousOn (fderiv ℝ F) S) (hx : x ∈ S) (hy : y ∈ S) :
    slopeMean F x y (y-x) = F y - F x := by
  let c (t : ℝ) := x + t • (y-x)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => F (c t)) (fderiv ℝ F (c t) (y-x)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h : HasDerivAt c (y-x) t := by
      simpa only [one_smul,c] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    exact (hf _ (hs.add_smul_sub_mem hx hy ht)).hasFDerivAt.comp_hasDerivAt t h
  have hu := on_segment hs hc hx hy
  rw [slopeMean,ContinuousLinearMap.intervalIntegral_apply
    (hu.intervalIntegrable_of_Icc (μ:=volume) zero_le_one)]
  simpa [c] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hu.clm_apply (continuousOn_const (c:=y-x))).intervalIntegrable_of_Icc (μ:=volume) zero_le_one)

private theorem affine_distance (x y x' y' : E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (x + t • (y-x)) (x' + t • (y'-x')) ≤ max (dist x x') (dist y y') := by
  let R := max (dist x x') (dist y y')
  have hx : x-x' ∈ closedBall (0:E) R :=
    mem_closedBall_zero_iff.mpr ((dist_eq_norm x x').symm.le.trans (le_max_left _ _))
  have hy : y-y' ∈ closedBall (0:E) R :=
    mem_closedBall_zero_iff.mpr ((dist_eq_norm y y').symm.le.trans (le_max_right _ _))
  have h := mem_closedBall_zero_iff.mp ((convex_closedBall (0:E) R).add_smul_sub_mem hx hy ht)
  rw [dist_eq_norm,add_sub_add_comm,← smul_sub,sub_sub_sub_comm y x y' x']
  exact h

theorem slopeMean_dist (hs : Convex ℝ S) {K : ℝ≥0}
    (hk : LipschitzOnWith K (fderiv ℝ F) S) (hx : x ∈ S) (hy : y ∈ S)
    {x' y' : E} (hx' : x' ∈ S) (hy' : y' ∈ S) :
    dist (slopeMean F x y) (slopeMean F x' y') ≤ K * max (dist x x') (dist y y') := by
  have hi := (on_segment hs hk.continuousOn hx hy).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  have hi' := (on_segment hs hk.continuousOn hx' hy').intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  rw [dist_eq_norm, slopeMean,slopeMean,← intervalIntegral.integral_sub hi hi']
  suffices ‖∫ t in (0:ℝ)..1, fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F (x' + t • (y' - x'))‖ ≤
      (K:ℝ) * max (dist x x') (dist y y') * |(1:ℝ) - 0| by simpa using this
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have h : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa [uIoc] using ht)
  rw [← dist_eq_norm]
  exact (hk.dist_le_mul _ (hs.add_smul_sub_mem hx hy h)
    _ (hs.add_smul_sub_mem hx' hy' h)).trans
    (mul_le_mul_of_nonneg_left (affine_distance x y x' y' h) K.coe_nonneg)

end MAKH.Boot
