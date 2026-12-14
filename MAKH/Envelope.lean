module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Summable upper envelopes for the scale lemma

The first half constructs a summable sequence with arbitrarily large relative
margin. The second interpolates on geometric annuli with smooth plateaux.
This avoids differentiating a merely monotone function.
-/

open Filter Set Topology
open scoped ContDiff

namespace MAKH
namespace Envelope

/-- A summable nonincreasing positive sequence admits a summable
nonincreasing majorant which dominates it by every fixed factor in the tail. -/
theorem amplify {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ham : Antitone a) (hs : Summable a) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ Antitone b ∧ Summable b ∧
      ∀ C : ℝ, ∀ᶠ n in atTop, C * a n ≤ b n := by
  let u (m n : ℕ) := min (a n) (a m)
  have hu (m n) : 0 < u m n := lt_min (ha n) (ha m)
  have ht : Tendsto (fun m => ∑' n, u m n) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := u) (g := fun _ => (0 : ℝ))
      (𝓕 := atTop) hs (fun n => by
        simpa only [min_eq_right (ha n).le] using
          ((tendsto_const_nhds (x := a n)).min hs.tendsto_atTop_zero))
      (Eventually.of_forall fun m n => by
        rw [Real.norm_of_nonneg (hu m n).le]
        exact min_le_left _ _)
    simpa using h
  have ex (i : ℕ) : ∃ m, (∑' n, u m n) ≤ (1/2 : ℝ)^i :=
    (ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (1/2 : ℝ)^i))).exists
  choose k hk using ex
  let f : ℕ × ℕ → ℝ := fun p => u (k p.1) p.2
  have hnn : 0 ≤ f := fun p => (hu _ _).le
  have hsum : Summable f := by
    apply (summable_prod_of_nonneg hnn).mpr
    exact ⟨fun i => hs.of_nonneg_of_le (fun n => (hu _ _).le) (fun n => min_le_left _ _),
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
        (fun i => tsum_nonneg fun n => hnn (i,n)) hk⟩
  have hf : Summable (fun p : ℕ × ℕ => f p.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hsum
  obtain ⟨hrow, hcols⟩ := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f p.swap)
    (fun p => hnn p.swap)).mp hf
  refine ⟨fun n => ∑' i, u (k i) n, fun n => ?_, ?_, hcols, fun C => ?_⟩
  · exact (hu (k 0) n).trans_le ((hrow n).le_tsum 0 (fun i _ => (hu _ _).le))
  · intro i j hij
    exact (hrow j).tsum_le_tsum (fun m => min_le_min (ham hij) le_rfl) (hrow i)
  · obtain ⟨N, hN⟩ := exists_nat_ge C
    filter_upwards [eventually_ge_atTop ((Finset.range N).sup k)] with n hn
    calc
      C * a n ≤ (N : ℝ) * a n := mul_le_mul_of_nonneg_right hN (ha n).le
      _ = ∑ _i ∈ Finset.range N, a n := by simp
      _ = ∑ i ∈ Finset.range N, u (k i) n := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (min_eq_left (ham ((Finset.le_sup hi).trans hn))).symm
      _ ≤ _ := (hrow n).sum_le_tsum (Finset.range N) (fun i _ => (hu _ _).le)

noncomputable def scale (R : ℝ) (n : ℕ) := R * (1/2 : ℝ)^n

theorem scale_pos {R : ℝ} (h : 0 < R) (n : ℕ) : 0 < scale R n := by
  unfold scale
  positivity

theorem scale_succ (R : ℝ) (n : ℕ) : scale R (n+1) = scale R n / 2 := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_anti {R : ℝ} (h : 0 < R) : Antitone (scale R) :=
  antitone_nat_of_succ_le fun n => by rw [scale_succ]; linarith [scale_pos h n]

theorem scale_zero {R : ℝ} : Tendsto (scale R) atTop (𝓝 0) := by
  unfold scale
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := R)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))

theorem slice {R x : ℝ} (hR : 0 < R) (hx : 0 < x) (hxR : x ≤ R) :
    ∃ n : ℕ, scale R (n+1) ≤ x ∧ x ≤ scale R n := by
  have h : ∃ l, scale R (l+1) ≤ x := by
    obtain ⟨i, hi⟩ := (scale_zero (R := R)).eventually (ge_mem_nhds hx) |>.exists
    exact ⟨i,(scale_anti hR (Nat.le_succ i)).trans hi⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => simpa [scale] using hxR
  | succ i => exact (not_le.mp (Nat.find_min h (show i < Nat.find h by omega))).le

end Envelope
end MAKH
