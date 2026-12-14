module

public import MAKH.CTWSolveCompact

@[expose] public section
noncomputable section
open Set Metric
namespace MAKH.CTW

/-- A finite family of compact operators that jointly dominate the norm
of a map into a complete space proves that map compact. The target spaces
in the family may be different. -/
theorem rellich_finite {ι X Y : Type*} [Fintype ι] {Z : ι → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (u : X →L[ℝ] Y) (v : ∀ i, X →L[ℝ] Z i) (C : ι → ℝ) (hC : ∀ i, 0 < C i)
    (hc : ∀ i, IsCompactOperator (v i))
    (h : ∀ x, ‖u x‖^2 ≤ ∑ i, C i * ‖v i x‖^2) : IsCompactOperator u := by
  let V := ContinuousLinearMap.pi v
  let B := 1 + ∑ i, C i
  have h₀ : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  have hB : 0 < B := by unfold B; positivity
  have hnorm (x : X) : ‖u x‖ ≤ B * ‖V x‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    apply (h x).trans
    calc
      _ ≤ ∑ i, C i * ‖V x‖^2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pi_norm (V x) i) 2) (hC i).le
      _ = (∑ i, C i) * ‖V x‖^2 := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B;nlinarith) (sq_nonneg _)
  let S := closedBall (0:X) 1
  have hk (i : ι) : IsCompact (closure (v i '' S)) :=
    (hc i).isCompact_closure_image_of_bounded (f:=(v i).toLinearMap) isBounded_closedBall
  have ht : TotallyBounded (V '' S) := by
    apply (isCompact_pi_infinite hk).totallyBounded.subset
    rintro _ ⟨x,hx,rfl⟩ i
    exact subset_closure (mem_image_of_mem (v i) hx)
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall u.toLinearMap zero_lt_one).mpr
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨t,hsub,hfin,hcov⟩ := Metric.finite_approx_of_totallyBounded ht (ε/B) (by positivity)
  have hpre (z : t) : ∃ x ∈ S, V x = z.val := hsub z.property
  choose q hq he using hpre
  let : Finite t := hfin.to_subtype
  refine ⟨range (fun z : t => u (q z)),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,hd⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem V hx))
  let z : t := ⟨a,ha⟩
  refine mem_iUnion₂.mpr ⟨u (q z),⟨z,rfl⟩,?_⟩
  have hd' : dist (V x) (V (q z)) < ε / B := by rw [he]; exact hd
  rw [dist_eq_norm,← map_sub] at hd'
  change dist (u x) (u (q z)) < ε
  rw [dist_eq_norm,← map_sub]
  exact (hnorm _).trans_lt ((lt_div_iff₀' hB).mp hd')

end MAKH.CTW
