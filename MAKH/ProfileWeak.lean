module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section

open Set Filter Topology Metric TopologicalSpace InnerProductSpace
namespace MAKH.Profile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sequential weak closedness of a norm-closed convex constraint. -/
theorem weak_closed {s : Set H} (hs : IsClosed s) (hc : Convex ℝ s)
    {u : ℕ → H} (hu : ∀ i, u i ∈ s) {v : H}
    (hl : ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u i)) atTop (𝓝 (L v))) :
    v ∈ s := by
  by_contra h
  obtain ⟨L,c,hL,hc'⟩ := geometric_hahn_banach_closed_point hc hs h
  exact hc'.not_ge (le_of_tendsto (hl L) (Eventually.of_forall fun i ↦ (hL _ (hu i)).le))

private theorem weak_separable [CompleteSpace H] [SeparableSpace H]
    (u : ℕ → H) (B : ℝ) (hb : ∀ i, ‖u i‖ ≤ B) :
    ∃ (v : H) (p : ℕ → ℕ), StrictMono p ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v)) := by
  let x := fun i ↦ StrongDual.toWeakDual (toDual ℝ H (u i))
  obtain ⟨a,_,p,hp,hl⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 B (x:=x) (by
    intro i
    change toDual ℝ H (u i) ∈ closedBall 0 B
    simpa only [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hb i)
  let v := (toDual ℝ H).symm a.toStrongDual
  refine ⟨v,p,hp,fun L ↦ ?_⟩
  let w := (toDual ℝ H).symm L
  have h := ((WeakDual.eval_continuous w).tendsto a).comp hl
  have he (y : H) : L y = inner ℝ y w :=
    (toDual_symm_apply (x:=y) (y:=L)).symm.trans (real_inner_comm _ _)
  simp only [he]
  rw [show inner ℝ v w = a w from toDual_symm_apply (y:=a.toStrongDual)]
  exact h

/-- Bounded sequences in any real Hilbert space have a weakly
converging subsequence. Separability is needed only on the closed span.
This applies to the interval L² space even without a separability instance. -/
theorem weak_subsequence [CompleteSpace H] (u : ℕ → H) (B : ℝ)
    (hb : ∀ i, ‖u i‖ ≤ B) {s : Set H} (hs : IsClosed s) (hc : Convex ℝ s)
    (hu : ∀ i, u i ∈ s) :
    ∃ v ∈ s, ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v)) := by
  let W := (Submodule.span ℝ (range u)).topologicalClosure
  let : CompleteSpace W := (show IsClosed (W : Set H) from isClosed_closure).completeSpace_coe
  let : SeparableSpace W :=
    ((Set.countable_range u).isSeparable.span (R:=ℝ)).closure.separableSpace
  let y := fun i ↦ (⟨u i,subset_closure (Submodule.subset_span (mem_range_self i))⟩ : W)
  obtain ⟨v,p,hp,hv⟩ := weak_separable y B hb
  have h (L : H →L[ℝ] ℝ) : Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v)) :=
    hv (L.comp W.subtypeL)
  exact ⟨v,weak_closed hs hc (fun i ↦ hu (p i)) h,p,hp,h⟩

/-- Loss of the squared norm along a weakly converging sequence. -/
theorem weak_defect {u : ℕ → H} {v : H}
    (hl : ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u i)) atTop (𝓝 (L v)))
    {b : ℝ} (hb : Tendsto (fun i ↦ ‖u i‖ ^ 2) atTop (𝓝 b)) :
    Tendsto (fun i ↦ ‖u i - v‖ ^ 2) atTop (𝓝 (b - ‖v‖ ^ 2)) := by
  have ht : Tendsto (fun i ↦ inner ℝ v (u i)) atTop (𝓝 (inner ℝ v v)) := hl (innerSL ℝ v)
  rw [real_inner_self_eq_norm_sq] at ht
  convert ((hb.sub (ht.const_mul 2)).add_const (‖v‖ ^ 2)) using 2
  · rw [norm_sub_sq_real, real_inner_comm]
  · ring

end MAKH.Profile
