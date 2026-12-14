module

public import MAKH.TraceWindowDistance

@[expose] public section

open Filter Metric Set Topology
namespace MAKH.Frozen

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]

/-- A uniform continuity radius for all members of a family on a compact
set. Neighbourhoods need only cover the compact set. -/
theorem uniform_on_compact (K : Set X) (hK : IsCompact K) (f : Z → X → Y)
    (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a : Z, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ → dist (f a x) (f a y) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a : Z, ∀ x ∈ K, ∀ y ∈ K,
      dist x y ≤ δ → dist (f a x) (f a y) < ε := by
  intro ε hε
  have hs (z : K) : ∃ U : Set X, IsOpen U ∧ (z:X) ∈ U ∧
      ∀ a : Z, ∀ x ∈ U, ∀ y ∈ U, dist (f a x) (f a y) < ε := by
    obtain ⟨V,hV,hv⟩ := h z z.2
    obtain ⟨δ,hδ,hd⟩ := hv ε hε
    refine ⟨interior V ∩ ball (z:X) (δ/2),isOpen_interior.inter isOpen_ball,
      ⟨mem_interior_iff_mem_nhds.mpr hV,mem_ball_self (half_pos hδ)⟩,?_⟩
    rintro a x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    apply hd a x (interior_subset hx) y (interior_subset hy)
    exact (dist_triangle_right x y z).trans
      ((add_le_add (mem_ball.mp hx').le (mem_ball.mp hy').le).trans_eq (add_halves δ))
  choose U ho hu hd using hs
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric hK ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro a x hx y _ hxy
  obtain ⟨z,hz⟩ := hc x hx
  exact hd z a x (hz (mem_ball_self hδ)) y
    (hz (mem_ball.mpr ((dist_comm y x).trans_lt (hxy.trans_lt (half_lt_self hδ)))))

end MAKH.Frozen
