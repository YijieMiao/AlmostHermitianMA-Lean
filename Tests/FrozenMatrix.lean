module

import MAKH

open Matrix Set MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : ℝ}

-- L1766–1789. On the entire order interval, inversion preserves the interval.
example (hκ : 0 < κ) {T : Matrix ι ι ℂ} (hT : T ∈ window ι κ) :
    T.PosDef ∧ κ • (1 : Matrix ι ι ℂ) ≤ T⁻¹ ∧ T⁻¹ ≤ κ⁻¹ • (1 : Matrix ι ι ℂ) ∧ ‖T⁻¹‖ ≤ κ⁻¹ :=
  inverse_bounds hκ hT

example (hκ : 0 < κ) {T H : Matrix ι ι ℂ} (hT : T ∈ window ι κ) (hH : H.PosSemidef) :
    κ * H.trace.re ≤ (T⁻¹ * H).trace.re ∧ (T⁻¹ * H).trace.re ≤ κ⁻¹ * H.trace.re :=
  slope_bounds hκ hT hH

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (A : Matrix ι ι ℂ) :
    IsLeast ((fun T : Matrix ι ι ℂ => Real.log T.det.re + (T⁻¹ * (A - T)).trace.re) ''
      Icc (κ • (1 : Matrix ι ι ℂ)) (κ⁻¹ • (1 : Matrix ι ι ℂ))) (extend κ A) :=
  extend_isLeast hκ h₁ A

example (hκ : 0 < κ) (h₁ : κ ≤ 1) {A : Matrix ι ι ℂ} (hA : A ∈ window ι κ) :
    extend κ A = Real.log A.det.re :=
  extend_exact hκ h₁ hA

example (hκ : 0 < κ) (h₁ : κ ≤ 1) :
    ConcaveOn ℝ (Set.univ : Set (Matrix ι ι ℂ)) (extend κ) :=
  extend_concave hκ h₁

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (A : Matrix ι ι ℂ) {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) :
    κ * H.trace.re ≤ extend κ (A + H) - extend κ A ∧
      extend κ (A + H) - extend κ A ≤ κ⁻¹ * H.trace.re :=
  extend_elliptic hκ h₁ A hH

example (hκ : 0 < κ) (h₁ : κ ≤ 1) (A B : Matrix ι ι ℂ) :
    |extend κ A - extend κ B| ≤ Fintype.card ι * κ⁻¹ * ‖A - B‖ :=
  extend_lipschitz hκ h₁ A B

example {X Y H : Matrix ι ι ℂ} (h : X ≤ Y) (hH : H.PosSemidef) :
    (X * H).trace.re ≤ (Y * H).trace.re :=
  MAKH.Frozen.trace_mono h hH

example (hκ : 0 < κ) (h₁ : κ ≤ 1) : (1 : Matrix ι ι ℂ) ∈ window ι κ :=
  window_one hκ h₁
