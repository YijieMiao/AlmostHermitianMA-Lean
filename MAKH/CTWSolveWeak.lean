module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MAKH.CTW

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- For the inclusion `a : H¹ → L²` and a drift term `b`, the weak form
of `s - Δ - b`. Subtracting one accounts for the mass in the H¹ norm. -/
def shiftForm (a b : H →L[ℝ] K) (s : ℝ) : H →L[ℝ] H →L[ℝ] ℝ :=
  innerSL ℝ + (s - 1) • (innerSL ℝ).bilinearComp a a - (innerSL ℝ).bilinearComp b a

theorem shiftForm_apply (a b : H →L[ℝ] K) (s : ℝ) (u v : H) :
    shiftForm a b s u v = ⟪u,v⟫_ℝ + (s-1) * ⟪a u,a v⟫_ℝ - ⟪b u,a v⟫_ℝ :=
  rfl

/-- The norm of the drift determines a sufficient shift. No smallness or
symmetry condition on the first-order term is required. -/
theorem shiftForm_bound (a b : H →L[ℝ] K) {s : ℝ} (hs : 1 + ‖b‖^2 ≤ s) (u : H) :
    (1/2 : ℝ) * ‖u‖ * ‖u‖ ≤ shiftForm a b s u u := by
  rw [shiftForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hd := (real_inner_le_norm (b u) (a u)).trans
    (mul_le_mul_of_nonneg_right (b.le_opNorm u) (norm_nonneg _))
  have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖a u‖)
  linarith [sq_nonneg (‖u‖ - ‖b‖ * ‖a u‖), sq_nonneg (‖b‖ * ‖a u‖)]

variable [CompleteSpace H]

/-- Every continuous forcing functional, including those from L² data,
has a unique energy solution. -/
theorem weak_shift (a b : H →L[ℝ] K) {s : ℝ} (hs : 1 + ‖b‖^2 ≤ s)
    (ℓ : H →L[ℝ] ℝ) :
    ∃! u : H, ∀ v, shiftForm a b s u v = ℓ v := by
  have hc : IsCoercive (shiftForm a b s) :=
    ⟨1/2, by positivity, shiftForm_bound a b hs⟩
  exact hc.existsUnique_forall_eq ℓ

omit [CompleteSpace H] in
theorem weak_shift_bound (a b : H →L[ℝ] K) {s : ℝ} (hs : 1 + ‖b‖^2 ≤ s)
    (ℓ : H →L[ℝ] ℝ) (u : H) (hu : ∀ v, shiftForm a b s u v = ℓ v) :
    ‖u‖ ≤ 2 * ‖ℓ‖ := by
  have h := shiftForm_bound a b hs u
  rw [hu] at h
  have h' := h.trans ((le_abs_self _).trans
    ((Real.norm_eq_abs _).ge.trans (ℓ.le_opNorm u)))
  rcases (norm_nonneg u).eq_or_lt with he|hp
  · rw [← he]
    positivity
  exact le_of_mul_le_mul_right (by linarith) hp

end MAKH.CTW
