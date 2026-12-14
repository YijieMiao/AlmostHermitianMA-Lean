module

import MAKH

open scoped ComplexOrder MatrixOrder

-- MA 3.5. Uniformity over all matrices, including matrices at different
-- points belonging to different solutions, is part of this test.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ A : Matrix ι ι ℂ, A.PosDef →
      c ≤ A.det.re → A.trace.re ≤ T →
      κ • (1 : Matrix ι ι ℂ) ≤ A ∧ A ≤ κ⁻¹ • (1 : Matrix ι ι ℂ) :=
  MAKH.uniform_ellipticity hc hT
