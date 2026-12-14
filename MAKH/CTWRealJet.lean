module

public import MAKH.CTWRealOscillation

@[expose] public section

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace MAKH.CTW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a ball a bound for the values and an oscillation bound at the
top order control all derivatives through that order, up to the boundary. -/
theorem local_jet_bound (k : ℕ) (x : E) {r A B : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, (∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ closedBall x r, ‖f y‖ ≤ A) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ m ≤ k, ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ m f y‖ ≤ C := by
  induction k generalizing B with
  | zero =>
    refine ⟨A,hA,fun f _ hf _ m hm y hy ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hm,norm_iteratedFDeriv_zero]
    exact hf y hy
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := center_derivative_bound (F := F) (k+1) x hr hA hB
    obtain ⟨D,hD,hd⟩ := ih (B := (B+C)*(r+r)) (by positivity)
    refine ⟨max (B+C) D, hD.trans (le_max_right _ _), fun f hf hu ho ↦ ?_⟩
    have hbound (y : E) (hy : y ∈ closedBall x r) : ‖iteratedFDeriv ℝ (k+1) f y‖ ≤ B+C := by
      have hi := ho y hy x (mem_closedBall_self hr.le)
      exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hi)).trans
        (add_le_add le_rfl (hc f hf hu ho))
    have hosc (y : E) (hy : y ∈ closedBall x r) (z : E) (hz : z ∈ closedBall x r) :
        ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ ≤ (B+C)*(r+r) := by
      have hh : ‖y-z‖ ≤ r+r := by
        rw [← dist_eq_norm]
        exact (dist_triangle y x z).trans
          (add_le_add (mem_closedBall.mp hy) (by rw [dist_comm]; exact mem_closedBall.mp hz))
      have hd' (p : E) (hp : p ∈ closedBall x r) :
          DifferentiableAt ℝ (iteratedFDeriv ℝ k f) p :=
        (hf p hp).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top _)
      refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd' ?_ hz hy).trans
        (mul_le_mul_of_nonneg_left hh (add_nonneg hB hC))
      intro p hp
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound p hp
    intro m hm y hy
    rcases Nat.eq_or_lt_of_le hm with h|h
    · subst m
      exact (hbound y hy).trans (le_max_left _ _)
    exact (hd f hf hu hosc m (Nat.le_of_lt_succ h) y hy).trans (le_max_right _ _)

end MAKH.CTW
