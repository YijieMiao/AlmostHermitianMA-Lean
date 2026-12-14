module

public import MAKH.CTWContinueCompact

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- Absorb the zero-order perturbation into the unshifted estimate.
The constants can depend on the background and on the shift. -/
theorem shifted_estimate (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (he : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * (‖L x‖ + ‖ev (ι x)‖))
    (s : ℝ) (hs : 0 < s) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖) := by
  obtain ⟨K,hK,h⟩ := he
  obtain ⟨C,hC,hc⟩ := hint (2*K*s)⁻¹ (by positivity)
  refine ⟨2*K*(1 + s*C), by positivity, fun x ↦ ?_⟩
  have hL : ‖L x‖ ≤ ‖L x - s • ι x‖ + s * ‖ι x‖ := by
    simpa only [sub_add_cancel, norm_smul, Real.norm_of_nonneg hs.le] using
      norm_add_le (L x - s • ι x) (s • ι x)
  have hι := mul_le_mul_of_nonneg_left (hc x) (by positivity : 0 ≤ 2*K*s)
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2*K*s ≠ 0),
    one_mul] at hι
  linarith only [h x, hι, mul_le_mul_of_nonneg_left hL hK.le,
    show 0 ≤ K*s*C*‖L x - s • ι x‖ by positivity]

end MAKH.CTW
