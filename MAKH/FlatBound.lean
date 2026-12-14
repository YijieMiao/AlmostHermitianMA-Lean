module

public import MAKH.FlatBoundEst

@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace MAKH.Flat

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : Torus n → ℝ}
set_option maxHeartbeats 1200000

/-- Uniform comparison of the periodic lift and the intrinsic norms
of §5.2. One constant works before the potential is chosen. Neither
normalization nor a positive dimension is necessary. -/
theorem cover_bounds (e : V ≃L[ℝ] Cover n) :
    ∃ D : ℝ, 0 < D ∧
      (∀ x y : V, flatDist (project (e x)) (project (e y)) ≤ D * ‖x-y‖) ∧
      ∀ φ : Torus n → ℝ, ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ →
        let u := φ ∘ project ∘ e
        ContDiff ℝ ∞ u ∧ ∃ H : ℝ, 0 ≤ H ∧
          IsGreatest (range (fun z => ‖Jet.d2 u z‖)) H ∧
          (∀ z, ‖fderiv ℝ u z‖ ≤ D*H) ∧ hessSup φ ≤ D*H := by
  let B := ‖(eucl n).comp e.toContinuousLinearMap‖
  let C := ‖e.symm.toContinuousLinearMap‖
  let D := max (max 1 B) (max C (n*C^2))
  have hD : 0 < D := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have h₁ : B ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : n*C^2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hD,fun x y => (flatDist_cover_le e x y).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)),?_⟩
  intro φ hφ u
  obtain ⟨H,hH,hh⟩ := lift_d2_greatest e hφ
  have hd (z : V) : ‖Jet.d2 u z‖ ≤ H := hh.2 ⟨z,rfl⟩
  exact ⟨lift_smooth_flat e hφ,H,hH,hh,
    fun z => (lift_gradient e hφ hd z).trans (mul_le_mul_of_nonneg_right h₂ hH),
    (lift_hessSup e hφ hH hd).trans (mul_le_mul_of_nonneg_right h₃ hH)⟩
end MAKH.Flat
