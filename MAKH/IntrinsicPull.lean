module

public import MAKH.IntrinsicDensity

@[expose] public section

/-!
# Pullback of the real exterior equation

The dual map induces an algebra homomorphism, so powers of genuine
exterior forms transform together. No orientation or invertibility
of the change of variables is needed for the forward implication.
-/

namespace MAKH.Intrinsic

open Module

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- On every homogeneous degree, the exterior-algebra pullback is evaluated
by applying the given linear map to all the vectors. -/
theorem wedge_pull_eval {k : ℕ} (T : E →ₗ[ℝ] F)
    {w : ExteriorAlgebra ℝ (Dual ℝ F)} (hw : w ∈ ⋀[ℝ]^k (Dual ℝ F)) (v : Fin k → E) :
    wedgeEval v (ExteriorAlgebra.map T.dualMap w) = wedgeEval (T ∘ v) w := by
  let i := (⋀[ℝ]^k (Dual ℝ F)).subtype
  have he : (wedgeEval v).comp ((ExteriorAlgebra.map T.dualMap).toLinearMap.comp i) =
      (wedgeEval (T ∘ v)).comp i := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    change wedgeEval v (ExteriorAlgebra.map T.dualMap (ExteriorAlgebra.ιMulti ℝ k x)) =
      wedgeEval (T ∘ v) (ExteriorAlgebra.ιMulti ℝ k x)
    rw [ExteriorAlgebra.map_apply_ιMulti, wedgeEval_multi, wedgeEval_multi]
    rfl
  have h := DFunLike.congr_fun he (⟨w,hw⟩ : ⋀[ℝ]^k (Dual ℝ F))
  exact h

theorem wedge_pull_mem {k : ℕ} (T : E →ₗ[ℝ] F)
    {w : ExteriorAlgebra ℝ (Dual ℝ F)} (hw : w ∈ ⋀[ℝ]^k (Dual ℝ F)) :
    ExteriorAlgebra.map T.dualMap w ∈ ⋀[ℝ]^k (Dual ℝ E) := by
  let u : ⋀[ℝ]^k (Dual ℝ F) := ⟨w,hw⟩
  have hu := (exteriorPower.map k T.dualMap u).property
  rw [exteriorPower.coe_map] at hu
  exact hu

end Algebra

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ}

/-- Identification of the algebraic pullback from the bilinear evaluation formula. -/
theorem realWedge_pull (A : F →L[ℝ] F →L[ℝ] ℝ) (C : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hc : ∀ X Y, C X Y = -C Y X)
    (T : E →L[ℝ] F) (hC : ∀ X Y, C X Y = A (T X) (T Y)) :
    ExteriorAlgebra.map T.toLinearMap.dualMap (realWedge A ha) = realWedge C hc := by
  have hm := asRealWedge_mem A.toLinearMap₁₂ ha
  apply wedgeEval_two_ext (wedge_pull_mem T.toLinearMap hm)
    (asRealWedge_mem C.toLinearMap₁₂ hc)
  intro X Y
  rw [wedge_pull_eval T.toLinearMap hm]
  have he : T.toLinearMap ∘ ![X,Y] = ![T X,T Y] := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact (asRealWedge_eval A.toLinearMap₁₂ ha (T X) (T Y)).trans
    ((hC X Y).symm.trans (asRealWedge_eval C.toLinearMap₁₂ hc X Y).symm)

/-- The same density factor persists under pullback, including for a singular map. -/
theorem realWedge_pull_smul (A B : F →L[ℝ] F →L[ℝ] ℝ) (C D : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hb : ∀ X Y, B X Y = -B Y X)
    (hc : ∀ X Y, C X Y = -C Y X) (hd : ∀ X Y, D X Y = -D Y X)
    (T : E →L[ℝ] F) (hC : ∀ X Y, C X Y = A (T X) (T Y))
    (hD : ∀ X Y, D X Y = B (T X) (T Y)) {c : ℝ}
    (he : realWedge A ha ^ n = c • realWedge B hb ^ n) :
    realWedge C hc ^ n = c • realWedge D hd ^ n := by
  have h := congrArg (ExteriorAlgebra.map T.toLinearMap.dualMap) he
  rw [map_pow, map_smul, map_pow, realWedge_pull A C ha hc T hC,
    realWedge_pull B D hb hd T hD] at h
  exact h

/-- Equality of volume forms after a change of coordinates on one chart space. -/
theorem realWedge_pull_eq (A B C D : E →L[ℝ] E →L[ℝ] ℝ)
    (ha : ∀ X Y, A X Y = -A Y X) (hb : ∀ X Y, B X Y = -B Y X)
    (hc : ∀ X Y, C X Y = -C Y X) (hd : ∀ X Y, D X Y = -D Y X)
    (T : E →L[ℝ] E) (hC : ∀ X Y, C X Y = A (T X) (T Y))
    (hD : ∀ X Y, D X Y = B (T X) (T Y))
    (he : realWedge A ha ^ n = realWedge B hb ^ n) :
    realWedge C hc ^ n = realWedge D hd ^ n := by
  simpa only [one_smul] using realWedge_pull_smul A B C D ha hb hc hd T hC hD (n := n)
    (c := 1) (by rw [one_smul, he])

end MAKH.Intrinsic
