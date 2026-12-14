module

public import MAKH.TraceWindowCompact

@[expose] public section
open Filter Metric Set Topology
namespace MAKH.Frozen
variable {ι X Y Z : Type*} [Finite ι] [MetricSpace X] [MetricSpace Y]

/-- One radius and one nondecreasing modulus work on all finitely many
chart sets, even for the empty solution family. The supremum is over
distances at most the chosen radius and is bounded everywhere. -/
theorem finite_modulus (K : ι → Set X) (f : ι → Z → X → Y)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : Z, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ δ → dist (f i a x) (f i a y) < ε) :
    ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
    Tendsto m (𝓝[>] 0) (𝓝 0) ∧ ∀ i, ∀ a : Z, ∀ x ∈ K i, ∀ y ∈ K i,
      dist x y < r → dist (f i a x) (f i a y) ≤ m (dist x y) := by
  have hu (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ a : Z, ∀ x ∈ K i, ∀ y ∈ K i,
        dist x y ≤ δ → dist (f i a x) (f i a y) < ε := by
    have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ∀ a : Z, ∀ x ∈ K i, ∀ y ∈ K i,
        dist x y ≤ δ → dist (f i a x) (f i a y) < ε := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨d,hd,hv⟩ := h i ε hε
      filter_upwards [Ioc_mem_nhdsGT hd] with t ht a x hx y hy hxy
      exact hv a x hx y hy (hxy.trans ht.2)
    obtain ⟨δ,hδ,h⟩ := (Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)) he).exists
    exact ⟨δ,hδ.1,h⟩
  obtain ⟨r,hr,hr'⟩ := hu 1 one_pos
  let S (t : ℝ) := insert (0:ℝ) {b | ∃ i, ∃ a : Z, ∃ x ∈ K i, ∃ y ∈ K i,
    dist x y ≤ min t r ∧ b = dist (f i a x) (f i a y)}
  have hb (t : ℝ) : BddAbove (S t) := by
    refine ⟨1,?_⟩
    rintro b (rfl|⟨i,a,x,hx,y,hy,hxy,rfl⟩)
    · exact zero_le_one
    exact (hr' i a x hx y hy (le_min_iff.mp hxy).2).le
  have hn (t : ℝ) : 0 ≤ sSup (S t) := le_csSup (hb t) (mem_insert _ _)
  refine ⟨r,fun t => sSup (S t),hr,?_,?_,?_,?_⟩
  · intro t u htu
    refine csSup_le (insert_nonempty _ _) ?_
    rintro b (rfl|⟨i,a,x,hx,y,hy,hxy,rfl⟩)
    · exact hn u
    exact le_csSup (hb u) (Or.inr ⟨i,a,x,hx,y,hy,hxy.trans (min_le_min_right _ htu),rfl⟩)
  · apply le_antisymm _ (hn 0)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro b (rfl|⟨i,a,x,hx,y,hy,hxy,rfl⟩)
    · exact le_rfl
    have h := dist_le_zero.mp (le_min_iff.mp hxy).1
    simp only [h,dist_self,le_refl]
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨d,hd,hv⟩ := hu (ε/2) (half_pos hε)
    filter_upwards [Ioc_mem_nhdsGT hd] with t ht
    rw [Real.dist_eq, sub_zero,abs_of_nonneg (hn t)]
    refine (csSup_le (insert_nonempty _ _) ?_).trans_lt (half_lt_self hε)
    rintro b (rfl|⟨i,a,x,hx,y,hy,hxy,rfl⟩)
    · exact (half_pos hε).le
    exact (hv i a x hx y hy ((le_min_iff.mp hxy).1.trans ht.2)).le
  · intro i a x hx y hy hxy
    exact le_csSup (hb _) (Or.inr ⟨i,a,x,hx,y,hy,le_min le_rfl hxy.le,rfl⟩)

end MAKH.Frozen
