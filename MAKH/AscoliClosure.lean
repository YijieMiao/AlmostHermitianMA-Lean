module

public import MAKH.AscoliChart

@[expose] public section

/-!
# Bounds on open coordinate sets suffice

The smaller coordinate balls in MA are open. The approximating potentials
are C² around their closures, so one can invoke compactness without
assuming extra estimates on their boundaries.
-/

noncomputable section
open Filter Topology Set

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [NormedAddCommGroup Y] {U : Set E} {C : ℝ}

omit [NormedSpace ℝ E] in
private theorem norm_on_closure {f : E → Y} {x : E}
    (hx : x ∈ closure U) (hc : ContinuousAt f x) (h : ∀ z ∈ U, ‖f z‖ ≤ C) :
    ‖f x‖ ≤ C :=
  ContinuousWithinAt.closure_le hx hc.norm.continuousWithinAt continuousWithinAt_const h

/-- Extend a simultaneous zeroth, first, and second derivative bound. -/
theorem jet_bound_closure {u : E → ℝ} {x : E}
    (hx : x ∈ closure U) (hc : ContDiffAt ℝ 2 u x) (h : ∀ z ∈ U, JetBound C u z) :
    JetBound C u x := by
  have hd := hc.fderiv_right (m := 1) le_rfl
  exact ⟨norm_on_closure hx hc.continuousAt (fun z hz ↦ (h z hz).1),
    norm_on_closure (Y := E →L[ℝ] ℝ) hx hd.continuousAt (fun z hz ↦ (h z hz).2.1),
    norm_on_closure (Y := E →L[ℝ] E →L[ℝ] ℝ) hx (hd.continuousAt_fderiv one_ne_zero)
      (fun z hz ↦ (h z hz).2.2)⟩

omit [NormedSpace ℝ E] in
/-- Extend a two-point bound by closing the product set. -/
theorem power_bound_closure {f : E → Y} {α : ℝ} (hα : 0 < α)
    (hc : ∀ z ∈ closure U, ContinuousAt f z)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ‖f x - f y‖ ≤ C * ‖x-y‖ ^ α)
    (x : E) (hx : x ∈ closure U) (y : E) (hy : y ∈ closure U) :
    ‖f x - f y‖ ≤ C * ‖x-y‖ ^ α := by
  have hp : (x,y) ∈ closure (U ×ˢ U) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have h₁ : ContinuousAt (fun z : E × E ↦ ‖f z.1 - f z.2‖) (x,y) :=
    (((hc x hx).comp continuousAt_fst).sub ((hc y hy).comp continuousAt_snd)).norm
  have h₂ : ContinuousAt (fun z : E × E ↦ C * ‖z.1-z.2‖ ^ α) (x,y) :=
    continuousAt_const.mul
      ((continuousAt_fst.sub continuousAt_snd).norm.rpow_const (Or.inr hα.le))
  refine ContinuousWithinAt.closure_le hp h₁.continuousWithinAt h₂.continuousWithinAt ?_
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  by_cases he : a = b
  · simp [he,Real.zero_rpow hα.ne']
  · exact h a ha b hb he

end MAKH.Chart

namespace MAKH.AH

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {p : ι → M} {K : ι → Set E}

/-- Taking the closure of the interiors preserves the chosen open patches
even if the family includes redundant compact sets of empty interior. -/
theorem CoordinateCover.closed_interiors (hK : CoordinateCover p K) :
    CoordinateCover p (fun a ↦ closure (interior (K a))) ∧
    ∀ a, interior (closure (interior (K a))) = interior (K a) := by
  have hs (a : ι) : closure (interior (K a)) ⊆ K a :=
    closure_minimal interior_subset (hK.1 a).isClosed
  have he (a : ι) : interior (closure (interior (K a))) = interior (K a) :=
    Subset.antisymm (interior_mono (hs a)) (interior_maximal subset_closure isOpen_interior)
  refine ⟨⟨fun a ↦ (hK.1 a).of_isClosed_subset isClosed_closure (hs a),
    fun a ↦ (hK.2.1 a).interior.closure,fun a ↦ (hs a).trans (hK.2.2.1 a),?_⟩,he⟩
  intro x
  obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
  exact ⟨a,ha,(he a).symm ▸ hx⟩

end MAKH.AH
