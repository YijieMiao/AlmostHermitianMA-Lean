module

public import MAKH.CTWRellichFinite
public import MAKH.CTWSolveTransport

@[expose] public section
noncomputable section
open Set Metric Filter Topology MeasureTheory TopologicalSpace
namespace MAKH.CTW

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
   {μ : Measure M}

private theorem local_cover_sum {ι : Type*} [Fintype ι]
    (U : ι → Opens M) (hU : ∀ x, ∃ i, x ∈ U i) (u : Lp ℝ 2 μ) :
    ‖u‖^2 ≤ ∑ i, (∫ x in (U i : Set M), ‖u x‖^2 ∂μ) := by
  let f : M → ℝ := fun x => ‖u x‖^2
  have hi : Integrable f μ := by
    have h : MemLp (⇑u) (↑(2:ℕ)) μ := by simpa using Lp.memLp u
    exact h.integrable_norm_pow (by decide)
  let g (i : ι) := (U i : Set M).indicator f
  have hg (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : Integrable (g i) μ :=
    hi.indicator (U i).isOpen.measurableSet
  have hle : f ≤ fun x => ∑ i, g i x := by
    intro x
    obtain ⟨i,hi⟩ := hU x
    have hnon (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) : 0 ≤ g j x :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    exact (indicator_of_mem hi f).symm.trans_le (Finset.single_le_sum hnon (Finset.mem_univ i))
  have he : ‖u‖^2 = ∫ x, f x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [f,real_inner_self_eq_norm_sq]
  rw [he]
  apply (integral_mono hi (integrable_finsetSum _ hg) hle).trans_eq
  rw [integral_finsetSum _ hg]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (U i).isOpen.measurableSet

/-- Local L² bounds by compact maps on a cover imply global compactness.
No choice of partition of unity is necessary. -/
theorem rellich_cover [CompactSpace M] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : M → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (u : X →L[ℝ] Lp ℝ 2 μ) (v : ∀ i, X →L[ℝ] Z i) (C : M → ℝ) (hC : ∀ i, 0 < C i)
    (hc : ∀ i, IsCompactOperator (v i)) (U : M → Opens M) (hU : ∀ x, x ∈ U x)
    (h : ∀ i w, (∫ x in (U i : Set M), ‖u w x‖^2 ∂μ) ≤ C i * ‖v i w‖^2) :
    IsCompactOperator u := by
  classical
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => (U x : Set M))
    (fun x _ => (U x).isOpen.mem_nhds (hU x))
  have hcov (x : M) : ∃ i : t, x ∈ U i.val := by
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨⟨i,hi⟩,hu⟩
  refine rellich_finite (Z:=fun i : t => Z i.val) u (fun i => v i.val) (fun i => C i.val)
    (fun i => hC i.val) (fun i => hc i.val) (fun w => ?_)
  exact (local_cover_sum (fun i : t => U i.val) hcov (u w)).trans
    (Finset.sum_le_sum fun i _ => h i.val w)

end MAKH.CTW
