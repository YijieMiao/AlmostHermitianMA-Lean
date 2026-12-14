module

public import MAKH.IntrinsicWedge
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Normalizing an arbitrary pointwise background metric in chart coordinates

A chart need not be isometric at the center. We construct the change of frame T
from the positive (1,1)-form itself and conjugate the almost complex structure
by T. This is a pointwise choice, with no frame smoothness requirement.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace MAKH.Intrinsic

/-- The algebraic space W is given its norm only in this proof. -/
private theorem realize_metric {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ W = Module.finrank ℝ V)
    (g : W → W → ℝ) (hs : ∀ X Y, g X Y = g Y X)
    (ha : ∀ X Y Z, g (X + Y) Z = g X Z + g Y Z)
    (hm : ∀ r : ℝ, ∀ X Y, g (r • X) Y = r * g X Y)
    (hp : ∀ X, X ≠ 0 → 0 < g X X) :
    ∃ T : V ≃ₗ[ℝ] W, ∀ X Y, g (T X) (T Y) = ⟪X, Y⟫ := by
  let core : InnerProductSpace.Core ℝ W :=
    { inner := g
      conj_inner_symm := fun x y ↦ hs y x
      add_left := ha
      smul_left := fun x y z ↦ hm z x y
      re_inner_nonneg := fun x ↦ by
        change 0 ≤ g x x
        by_cases hx : x = 0
        · subst x
          simpa using (hm 0 0 0).ge
        · exact (hp x hx).le
      definite := fun x hx ↦ by
        by_contra hn
        exact (hp x hn).ne' hx }
  let nW := core.toNormedAddCommGroup
  let ip : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  let T := (stdOrthonormalBasis ℝ V).repr.trans
    (((stdOrthonormalBasis ℝ W).reindex (finCongr hd)).repr.symm)
  exact ⟨T.toLinearEquiv, T.inner_map_map⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
  (ω : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, ω X Y = -ω Y X)
  (ht : ∀ X Y, ω (j X) (j Y) = ω X Y) (hp : ∀ X, X ≠ 0 → 0 < ω X (j X))

include hjj hs ht hp in
theorem exists_metric_frame [FiniteDimensional ℝ E] :
    ∃ T : E ≃L[ℝ] E, ∀ X Y, ω (T X) (j (T Y)) = ⟪X, Y⟫ := by
  have hsym (X Y : E) : ω X (j Y) = ω Y (j X) := by
    rw [hs, form_J_left j hjj ω ht, neg_neg]
  obtain ⟨T, hT⟩ := realize_metric E (W := E) rfl (fun X Y ↦ ω X (j Y)) hsym
    (fun X Y Z ↦ by simp) (fun r X Y ↦ by simp) hp
  exact ⟨T.toContinuousLinearEquiv, hT⟩

variable (T : E ≃L[ℝ] E)

def frameJ (T : E ≃L[ℝ] E) (j : E →L[ℝ] E) : E →L[ℝ] E :=
  T.symm.toContinuousLinearMap.comp (j.comp T.toContinuousLinearMap)

def pullForm (T : E ≃L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip T.toContinuousLinearMap).comp
    (A.comp T.toContinuousLinearMap)

theorem pullForm_apply (X Y : E) : pullForm T ω X Y = ω (T X) (T Y) := rfl

theorem frameJ_apply (X : E) : T (frameJ T j X) = j (T X) :=
  T.apply_symm_apply _

include hjj in
theorem frameJ_sq (X : E) : frameJ T j (frameJ T j X) = -X := by
  apply T.injective
  rw [frameJ_apply, frameJ_apply, hjj, map_neg]

include hjj hs in
theorem frameJ_orthogonal (hT : ∀ X Y, ω (T X) (j (T Y)) = ⟪X, Y⟫) (X : E) :
    ‖frameJ T j X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hT, ← hT,
    frameJ_apply, hjj, map_neg, hs, neg_neg]

include ht in
theorem pull_metric (hT : ∀ X Y, ω (T X) (j (T Y)) = ⟪X, Y⟫) :
    pullForm T ω = fundamental (frameJ T j) := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  change ω (T X) (T Y) = ⟪frameJ T j X, Y⟫
  rw [← hT, frameJ_apply, ht]

include hs in
theorem pull_skew (X Y : E) : pullForm T ω X Y = -pullForm T ω Y X := hs _ _

include ht in
theorem pull_type (X Y : E) :
    pullForm T ω (frameJ T j X) (frameJ T j Y) = pullForm T ω X Y := by
  rw [pullForm_apply, pullForm_apply, frameJ_apply, frameJ_apply, ht]

include hp in
theorem pull_positive (X : E) (hX : X ≠ 0) :
    0 < pullForm T ω X (frameJ T j X) := by
  rw [pullForm_apply, frameJ_apply]
  exact hp _ (fun h ↦ hX (T.injective (h.trans (map_zero T).symm)))

end MAKH.Intrinsic
