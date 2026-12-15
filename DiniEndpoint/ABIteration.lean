module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The last summation in the ordinary Dini argument

The chains may depend on both the original solution and the refinement
index. We first send the index to infinity for each fixed solution.
No estimate on the speed of this first convergence is needed.
-/

@[expose] public section
open Filter Topology
noncomputable section
namespace MAKH.AB

/-- Positive part of the loss from one scale to the next. -/
def drop (M : ℕ → ℝ) (j : ℕ) : ℝ := max (M j - M (j + 1)) 0

theorem drop_nonneg (M : ℕ → ℝ) (j : ℕ) : 0 ≤ drop M j :=
  le_max_right _ _

/-- The term `b j` corresponds to the positive scale `t_{j+1}`.
The last term is harmless and makes the bound match the full dyadic sum. -/
structure Chain (M b : ℕ → ℝ) (C : ℝ) (N : ℕ) : Prop where
  start : 1 ≤ M 0
  finish : M N ≤ 1/4
  error : ∀ j, j < N → 0 ≤ b j
  step : ∀ j, j+1 < N → drop M (j+1) ≤ drop M j / 2 + C * b j

/-- Telescoping and summation before the limits. -/
theorem chain_bound {M b : ℕ → ℝ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : Chain M b C N) :
    (3:ℝ)/4 ≤ 2 * drop M 0 + 2 * C * ∑ j ∈ Finset.range N, b j := by
  have htel : 3/4 ≤ ∑ j ∈ Finset.range N, drop M j := by
    calc
      (3:ℝ)/4 ≤ M 0 - M N := by linarith only [h.start, h.finish]
      _ = ∑ j ∈ Finset.range N, (M j - M (j+1)) := (Finset.sum_range_sub' M N).symm
      _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_left _ _
  cases N with
  | zero => simp at htel; linarith only [htel]
  | succ n =>
    have hstep : (∑ j ∈ Finset.range n, drop M (j+1)) ≤
        ∑ j ∈ Finset.range n, (drop M j / 2 + C * b j) :=
      Finset.sum_le_sum fun j hj => h.step j (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hstep
    have hfront := Finset.sum_range_succ' (drop M) n
    have hback := Finset.sum_range_succ (drop M) n
    rw [Finset.sum_range_succ b]
    linarith only [hfront, hback, hstep, htel, drop_nonneg M n,
      mul_nonneg hC (h.error n (Nat.lt_succ_self n))]

/-- For each fixed input the first loss tends to zero. Even though the
chains themselves need not converge, their total error cannot be small. -/
theorem first_limit {b M : ℕ → ℕ → ℝ} {C η : ℝ} (hC : 0 ≤ C)
    (hM : Tendsto (fun N => drop (M N) 0) atTop (𝓝 0))
    (hc : ∀ᶠ N in atTop, Chain (M N) (b N) C N)
    (hb : ∀ N : ℕ, (∑ j ∈ Finset.range N, b N j) < η) :
    (3:ℝ)/4 ≤ 2 * C * η := by
  have hlim : Tendsto (fun N => 2 * drop (M N) 0 + 2 * C * η)
      atTop (𝓝 (2 * C * η)) := by
    simpa using (hM.const_mul 2).add_const (2 * C * η)
  apply ge_of_tendsto hlim
  filter_upwards [hc] with N hN
  exact (chain_bound hC hN).trans (by
    gcongr
    exact (hb N).le)

/-- The second limit rules out every sufficiently small blow-up scale.
In particular, the threshold for the refinement index may depend on the
input, even though the contraction and the error constant are uniform. -/
theorem no_chain {β : ℝ → ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ N : ℕ,
      (∑ j ∈ Finset.range N, β r N j) < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ¬ ∃ M : ℕ → ℕ → ℝ,
      Tendsto (fun N => drop (M N) 0) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, Chain (M N) (β r N) C N := by
  have hp : 0 < 4 * C + 4 := by positivity
  filter_upwards [hs (1/(4*C+4)) (by positivity)] with r hr
  rintro ⟨M, hM, hc⟩
  have h := first_limit hC hM hc hr
  rw [← mul_div_assoc, le_div_iff₀ hp] at h
  linarith only [h, hC]

end MAKH.AB
