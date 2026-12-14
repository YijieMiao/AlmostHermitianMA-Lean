module

public import MAKH.IntrinsicMatrix
public import MAKH.WedgeHermitian

@[expose] public section

/-!
# Pointwise Monge–Ampère equation for real (1,1)-forms

The real adapted frame has unit vectors eᵢ and Jeᵢ. In its dual coframe
i dzᵢ ∧ d z̄ᵢ = 2 dxᵢ ∧ dyᵢ. The factor 1/2 in asWedge ensures that its
evaluation agrees with the given two-form. Both sides of the Monge–Ampère
equation acquire the same power of this normalization.
-/

noncomputable section

namespace MAKH.Intrinsic

open Matrix Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (J : E →L[ℝ] E) (hJJ : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖)
  (A : E →L[ℝ] E →L[ℝ] ℝ) (ha : ∀ X Y, A X Y = -A Y X)
  (ht : ∀ X Y, A (J X) (J Y) = A X Y)
  (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (hb : ∀ i, b (.inr i) = J (b (.inl i)))

theorem coframe_surjective :
    Function.Surjective (fun X ↦ fun i ↦ (dx b i X, dy b i X)) := by
  intro w
  obtain ⟨X, hX⟩ := coordinates_surjective b (fun i ↦ (⟨(w i).1, (w i).2⟩ : ℂ))
  exact ⟨X, funext fun i ↦ Prod.ext (congrArg Complex.re (congrFun hX i))
    (congrArg Complex.im (congrFun hX i))⟩

theorem complexFrame_coordinates (X : E) :
    (fun i ↦ complexFrame (dx b) (dy b) i X) = coordinates b X := by
  funext i
  apply Complex.ext <;> simp [complexFrame_apply, coordinates]

include ho hb in
theorem fundamental_matrix : formMatrix J (fundamental J) b = 1 := by
  have hpair := orthonormal_iff_ite.mp b.orthonormal
  ext i j
  rw [Matrix.one_apply, formMatrix, Matrix.of_apply]
  apply Complex.ext
  · change ⟪J (b (.inl i)), J (b (.inl j))⟫ = _
    rw [inner_J_J J ho, hpair]
    simp [apply_ite Complex.re]
  · change ⟪J (b (.inl i)), b (.inl j)⟫ = _
    rw [← hb, hpair]
    simp [apply_ite Complex.im]

include ht hb in
theorem formMatrix_trace [FiniteDimensional ℝ E] :
    (formMatrix J A b).trace.re = complexTrace J A := by
  rw [complexTrace_adapted J A ht b hb, Matrix.trace]
  exact map_sum Complex.reCLM _ _

/-- The real two-form in the exterior algebra of the real dual. -/
def asWedge : ExteriorAlgebra ℝ (Dual ℝ E) :=
  (1/2 : ℝ) • hermitianForm (formMatrix J A b) (complexFrame (dx b) (dy b))

include hJJ ha ht hb in
theorem asWedge_eval (X Y : E) : wedgeEval ![X, Y] (asWedge J A b) = A X Y := by
  rw [asWedge, map_smul, smul_eq_mul, hermitianForm_eval (formMatrix_hermitian J hJJ A ha ht b),
    complexFrame_coordinates b X, complexFrame_coordinates b Y, formMatrix_eval J hJJ A ht b hb]
  dsimp only
  ring

include ho hb in
theorem fundamental_wedge :
    asWedge J (fundamental J) b = (1/2 : ℝ) • frameForm (dx b) (dy b) (fun _ ↦ 1) := by
  rw [asWedge, fundamental_matrix J ho b hb, hermitianForm_unit]

include ho hb in
theorem fundamental_top_ne_zero : asWedge J (fundamental J) b ^ n ≠ 0 := by
  rw [fundamental_wedge J ho b hb, smul_pow]
  exact smul_ne_zero (pow_ne_zero _ (by norm_num)) (frameForm_unit_pow_ne_zero
    (coframe_surjective b))

include hJJ ho ha ht hb in
/-- Density relative to the metric equals the complex determinant. -/
theorem asWedge_top :
    asWedge J A b ^ n = (formMatrix J A b).det.re • asWedge J (fundamental J) b ^ n := by
  rw [fundamental_wedge J ho b hb, asWedge, smul_pow, smul_pow,
    hermitianForm_pow (formMatrix_hermitian J hJJ A ha ht b), smul_comm]

include hJJ ho ha ht hb in
theorem asWedge_ratio (c : ℝ) :
    asWedge J A b ^ n = c • asWedge J (fundamental J) b ^ n ↔
      (formMatrix J A b).det.re = c := by
  rw [asWedge_top J hJJ ho A ha ht b hb, ← sub_eq_zero, ← sub_smul, smul_eq_zero,
    or_iff_left (fundamental_top_ne_zero J ho b hb), sub_eq_zero]

include hJJ ha ht hb in
theorem asWedge_equation (hp : ∀ X, X ≠ 0 → 0 < A X (J X))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, B X Y = -B Y X)
    (hB : ∀ X Y, B (J X) (J Y) = B X Y) (hBp : ∀ X, X ≠ 0 → 0 < B X (J X)) (c : ℝ) :
    asWedge J A b ^ n = c • asWedge J B b ^ n ↔
      (formMatrix J A b).det = (c : ℂ) * (formMatrix J B b).det := by
  have h₁ := (formMatrix_posDef_iff J hJJ A ha ht b hb).mpr hp
  have h₂ := (formMatrix_posDef_iff J hJJ B hs hB b hb).mpr hBp
  rw [asWedge, asWedge, smul_pow, smul_pow, smul_comm c, ← sub_eq_zero, ← smul_sub,
    smul_eq_zero, or_iff_right (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0)), sub_eq_zero]
  exact hermitianForm_equation h₁ h₂ (coframe_surjective b) c

/-- The paper's equation, at one point, in any adapted orthonormal frame. -/
theorem ma_equation_iff {I : E → E →L[ℝ] E} {x : E} (hII : ∀ X, I x (I x X) = -X)
    (ho : ∀ X, ‖I x X‖ = ‖X‖) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, b (.inr i) = I x (b (.inl i)))
    (u : E → ℝ) (hu : ∀ X, X ≠ 0 → 0 < deformedForm I u x X (I x X))
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hχ : ∀ X Y, χ X Y = -χ Y X)
    (hχJ : ∀ X Y, χ (I x X) (I x Y) = χ X Y) (hχp : ∀ X, X ≠ 0 → 0 < χ X (I x X))
    (F β : ℝ) :
    asWedge (I x) (deformedForm I u x) b ^ n =
        Real.exp (F + β) • asWedge (I x) χ b ^ n ↔
      (formMatrix (I x) (deformedForm I u x) b).det =
        (Real.exp (F + β) : ℂ) * (formMatrix (I x) χ b).det :=
  asWedge_equation (I x) hII _ (deformedForm_skew hII ho) (deformedForm_J hII ho)
    b he hu χ hχ hχJ hχp _

end MAKH.Intrinsic
