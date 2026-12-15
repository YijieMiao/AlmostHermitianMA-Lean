module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Decrease at the final scale

Here b j majorizes the error at the scale with index j+1. The upper
bound on the first maximum and the size of the last decrement are
kept separate from the conclusion about the final maximum.
-/

@[expose] public section
namespace MAKH.AB

/-- Bounds at the endpoints of the continuation paths. The last
inequality applies only above the truncation level. -/
structure LastStep (M b : ℕ → ℝ) (C : ℝ) (N : ℕ) : Prop where
  start : 1 ≤ M 0
  floor : ∀ j, j ≤ N → 1/4 ≤ M j
  error : ∀ j, j < N → 0 ≤ b j
  positive : 0 < N
  step : ∀ j, j < N → M (j+1) ≤ M j + C * b j
  decrease : ∃ C₀ c₁ D₀ : ℝ, M 0 ≤ C₀ ∧ C₀ + 3 < c₁ * D₀ ∧
    (1/4 < M N → M N + c₁ * D₀ ≤ M (N-1) + C * b (N-1))

variable {M b : ℕ → ℝ} {C : ℝ} {N : ℕ}

/-- Induction up to any intermediate scale. -/
theorem LastStep.partial_le (h : LastStep M b C N) {k : ℕ} (hk : k ≤ N) :
    M k ≤ M 0 + C * ∑ j ∈ Finset.range k, b j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact (h.step k hk).trans (by linarith only [ih (Nat.le_of_lt hk)])

/-- The temporary upper bound is improved uniformly along the chain. -/
theorem LastStep.improved (h : LastStep M b C N) (hC : 0 ≤ C)
    (hs : C * ∑ j ∈ Finset.range N, b j < 1) {k : ℕ} (hk : k ≤ N) :
    M k < M 0 + 1 := by
  have ht : ∑ j ∈ Finset.range k, b j ≤ ∑ j ∈ Finset.range N, b j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun j hj _ => h.error j (Finset.mem_range.mp hj))
  exact (h.partial_le hk).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_left ht hC, hs])

/-- The strict decrement at the final scale forces truncation. -/
theorem LastStep.finish (h : LastStep M b C N) (hC : 0 ≤ C)
    (hs : C * ∑ j ∈ Finset.range N, b j < 1) : M N ≤ 1/4 := by
  obtain ⟨C₀,c₁,D₀,h₀,hD,hd⟩ := h.decrease
  by_contra! hN
  have hn : N - 1 < N := Nat.sub_lt h.positive Nat.one_pos
  have hlast : b (N-1) ≤ ∑ j ∈ Finset.range N, b j :=
    Finset.single_le_sum (fun j hj => h.error j (Finset.mem_range.mp hj))
      (Finset.mem_range.mpr hn)
  have hsmall := (mul_le_mul_of_nonneg_left hlast hC).trans_lt hs
  linarith only [h₀, hD, hd hN, hN, h.improved hC hs hn.le, hsmall]

theorem LastStep.finish_eq (h : LastStep M b C N) (hC : 0 ≤ C)
    (hs : C * ∑ j ∈ Finset.range N, b j < 1) : M N = 1/4 :=
  le_antisymm (h.finish hC hs) (h.floor N le_rfl)

end MAKH.AB
