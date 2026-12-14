module

public import MAKH.WedgeComparePowers
public import MAKH.IntrinsicDensity

@[expose] public section
noncomputable section
namespace MAKH.AH

open MAKH.Intrinsic MAKH.ExteriorForms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {A B : E →L[ℝ] E →L[ℝ] ℝ}
  {hs : ∀ X Y, A X Y = -A Y X} {ht : ∀ X Y, B X Y = -B Y X}
  {α β : E [⋀^Fin 2]→L[ℝ] ℝ} {c : ℝ}

/-- Evaluation of a continuous two-form in the exterior algebra model. -/
theorem forms_realWedge (hs : ∀ X Y, A X Y = -A Y X)
    (hα : ∀ X Y, α ![X,Y] = A X Y) :
    forms E 2 ⟨realWedge A hs,asRealWedge_mem A.toLinearMap₁₂ hs⟩ = α := by
  ext v
  rw [forms_apply]
  have he : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  rw [← he]
  exact (asRealWedge_eval A.toLinearMap₁₂ hs (v 0) (v 1)).trans (hα _ _).symm

/-- No positivity, nondegeneracy, top degree, or choice of orientation
is needed for proportionality. -/
theorem wedgePow_iff_realWedge (hs : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, B X Y = -B Y X)
    (hα : ∀ X Y, α ![X,Y] = A X Y) (hβ : ∀ X Y, β ![X,Y] = B X Y) (n : ℕ) (c : ℝ) :
    α.wedgePow n = c • β.wedgePow n ↔ realWedge A hs ^ n = c • realWedge B ht ^ n := by
  rw [← forms_realWedge hs hα,← forms_realWedge ht hβ,wedgePow_eq_iff]

theorem wedgePow_of_realWedge
    (hα : ∀ X Y, α ![X,Y] = A X Y) (hβ : ∀ X Y, β ![X,Y] = B X Y)
    (he : realWedge A hs ^ n = c • realWedge B ht ^ n) :
    α.wedgePow n = c • β.wedgePow n :=
  (wedgePow_iff_realWedge hs ht hα hβ n c).mpr he

theorem wedgePow_ne_zero_of_realWedge (hβ : ∀ X Y, β ![X,Y] = B X Y)
    (h : realWedge B ht ^ n ≠ 0) : β.wedgePow n ≠ 0 := by
  intro he
  have hv := (wedgePow_iff_realWedge ht ht hβ hβ n 0).mp (by rw [zero_smul,he])
  exact h (by simpa only [zero_smul] using hv)

end MAKH.AH
