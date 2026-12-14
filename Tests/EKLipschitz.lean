module

import MAKH

open MAKH.Frozen Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] {l L : ℝ} {G : Matrix d d ℝ → ℝ}

-- Same constants and agreement on every real symmetric matrix.
example (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ UniformContinuous H ∧
      ∀ Q : Matrix d d ℝ, Q.IsHermitian → H Q = G Q :=
  exists_lipschitz_unit hl hL hG

open scoped Matrix.Norms.Elementwise NNReal

example (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G) :
    LipschitzWith ⟨L * (Fintype.card d : ℝ)^3, mul_nonneg (hl.le.trans hL) (by positivity)⟩
      (fun A : Matrix d d ℝ => G ((1/2:ℝ) • (A + Aᴴ))) :=
  symmetricProjection_lipschitz hl hL hG
