module

import MAKH

noncomputable section

open MAKH MAKH.TwoPoint
open Module Submodule
open scoped RealInnerProductSpace
open MAKH.Intrinsic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

example {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ R : E ≃ₗᵢ[ℝ] E, R u = v ∧
      (∀ y, ⟪u,y⟫ = 0 → ⟪v,y⟫ = 0 → R y = y) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖R x - x‖ ≤ 4 * ‖u-v‖ :=
  MAKH.TwoPoint.rotate_unit hu hv
