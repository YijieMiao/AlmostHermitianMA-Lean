module

import MAKH

open Matrix Set Metric MAKH.Frozen
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ η : ℝ} {d : Type*} [Fintype d] [DecidableEq d]

example (N : Matrix d d ℝ) : complexify d N = N.map Complex.ofReal := rfl

example (W V : Matrix d ι ℂ) :
    ‖project W - project V‖ ≤ (‖W‖ + ‖V‖) / 2 * ‖complexify d‖ * ‖W - V‖ :=
  project_lipschitz W V

example {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L L₀ : U →L[ℝ] Matrix ι ι ℂ) (g g₀ : U) {C K H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 ≤ r) (hL : ‖L‖ ≤ C) (hL₀ : ‖L₀‖ ≤ C)
    (hg : ‖g‖ ≤ K) (hl : ‖L - L₀‖ ≤ C * r) (hd : ‖g - g₀‖ ≤ K * (1 + H) * r) :
    ‖(1 : Matrix ι ι ℂ) + L g‖ ≤ 1 + C * K ∧
    ‖(1 : Matrix ι ι ℂ) + L g - (1 + L₀ g₀)‖ ≤ 2 * C * K * (1 + H) * r :=
  affine_coefficient L L₀ g g₀ hH hr hL hL₀ hg hl hd

-- Full ball supremum in MA (4.1) in chart coordinates.
example {X M : Type*} [PseudoMetricSpace X] [PseudoMetricSpace M]
    {c T C : ℝ} (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) :
    ∃ κ K : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < K ∧
    ∀ (x₀ : X) (s H r₀ D b : ℝ) (p : X → M) (F : M → ℝ) (G : X → ℝ) (Ω : ℝ → ℝ)
      (E : X → Matrix ι ι ℂ) (W : X → Matrix d ι ℂ) (N : X → Matrix d d ℝ),
    let A := fun x => E x + project (W x) (N x)
    0 < s → 0 ≤ H → D * s ≤ r₀ → MonotoneOn Ω (Icc 0 r₀) →
    (∀ u v, dist u v ≤ r₀ → |F u - F v| ≤ Ω (dist u v)) →
    (∀ x ∈ ball x₀ s, dist (p x) (p x₀) ≤ D * s) →
    (∀ x ∈ ball x₀ s, |G x - G x₀| ≤ C * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖E x - E x₀‖ ≤ C * (1 + H) * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖project (W x) - project (W x₀)‖ ≤ C * dist x x₀) →
    (∀ x ∈ ball x₀ s, ‖N x‖ ≤ C * (1 + H)) →
    (∀ x ∈ ball x₀ s, (A x).PosDef ∧ c ≤ (A x).det.re ∧ (A x).trace.re ≤ T) →
    (∀ x ∈ ball x₀ s, (A x).det.re = Real.exp (F (p x) + b - G x)) →
    (∀ x ∈ ball x₀ s, |op κ (E x₀) (W x₀) (N x) - Real.log (A x₀).det.re| ≤
      Ω (D*s) + K * (1 + H) * s) ∧
    sSup ((fun x => |op κ (E x₀) (W x₀) (N x) - Real.log (A x₀).det.re|) '' ball x₀ s)
      ≤ Ω (D*s) + K * (1 + H) * s :=
  frozen_defect hc hT hC

example {T E : Matrix ι ι ℂ} (hT : T.IsHermitian) (hE : E.IsHermitian)
    (W : Matrix d ι ℂ) {N : Matrix d d ℝ} (hN : N.IsSymm) :
    (T.det.re : ℂ) = T.det ∧
      (MAKH.Frozen.support T (E + project W N) : ℂ) =
        (Real.log T.det.re : ℂ) + (T⁻¹ * (E + project W N - T)).trace :=
  support_as_trace hT hE W hN
