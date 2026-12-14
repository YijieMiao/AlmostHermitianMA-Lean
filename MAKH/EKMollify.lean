module

public import MAKH.EKMollifyBase
public import MAKH.EKLipschitz

@[expose] public section

/-! Smooth approximation uniform on the entire real symmetric subspace,
with the original two ellipticity constants and value at the zero matrix. -/

open Matrix
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder

namespace MAKH.Frozen

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The smooth operator is globally defined. The comparison is at every
real symmetric matrix, including those of arbitrarily large norm. -/
theorem smooth_unit_approx {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ ContDiff ℝ ∞ H ∧
      ∀ Q : Matrix d d ℝ, Q.IsHermitian → |H Q - G Q| ≤ ε := by
  obtain ⟨F,hF,hu,h⟩ := exists_lipschitz_unit hl hL hG
  obtain ⟨H,hH,hs,hh⟩ := smooth_unit_uniform hF hu hε
  exact ⟨H,hH,hs,fun Q hQ ↦ (h Q hQ) ▸ hh Q⟩

end MAKH.Frozen
