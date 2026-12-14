module

import MAKH

open scoped ComplexOrder MatrixOrder

-- Source: ma_elliptic_F.tex, lines 1500–1502.
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (hA1 : A ≤ 1) :
    1 - A ≤ (-Real.log A.det.re) • (1 : Matrix ι ι ℂ) :=
  MAKH.matrix_contraction_gap hA hA1

-- Source: ma_elliptic_F.tex, lines 1494–1506.
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hNB : N ≤ B) :
    0 ≤ B - N ∧ B - N ≤ (Real.log B.det.re - Real.log N.det.re) • B :=
  MAKH.matrix_gap_le_log_det_gap hN hNB

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The final upper bound in the display at lines 1497–1499.
example {N B : Matrix ι ι ℂ} {δ L : ℝ} (hN : N.PosDef) (hNB : N ≤ B)
    (hδ : 0 ≤ δ) (hlog : Real.log B.det.re - Real.log N.det.re ≤ δ)
    (hL : B ≤ L • (1 : Matrix ι ι ℂ)) :
    0 ≤ B - N ∧ B - N ≤ δ • B ∧ δ • B ≤ (δ * L) • (1 : Matrix ι ι ℂ) :=
  MAKH.matrix_gap_le_smul hN hNB hδ hlog hL

example {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Real.log A.det.re = ∑ i, Real.log (hA.isHermitian.eigenvalues i) :=
  MAKH.matrix_log_det_eq_sum hA

-- The determinant in Section 3.2.
example (A T : Matrix ι ι ℂ) :
    (star T * A * T).det = A.det * (↑(‖T.det‖ ^ 2) : ℂ) :=
  MAKH.matrix_det_congruence A T

example {A T : Matrix ι ι ℂ} (hA : A.PosDef) (hT : IsUnit T) :
    Real.log (star T * A * T).det.re = Real.log A.det.re + 2 * Real.log ‖T.det‖ :=
  MAKH.matrix_log_det_congruence hA hT

example {A : Matrix ι ι ℂ} {c : ℝ} (hA : A.PosDef) (hc : 0 < c) :
    Real.log (c • A).det.re = Real.log A.det.re + Fintype.card ι * Real.log c :=
  MAKH.matrix_log_det_smul hA hc

example {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hB : B.PosDef) :
    Real.log N.det.re - Real.log B.det.re ≤ (B⁻¹ * (N - B)).trace.re :=
  MAKH.matrix_log_det_support hN hB

example {N B : Matrix ι ι ℂ} (hN : N.PosDef) (hNB : N ≤ B) :
    0 ≤ Real.log (B.det.re / N.det.re) :=
  MAKH.matrix_log_det_ratio_nonneg hN hNB

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {α : Type*} [MeasurableSpace α] {A : α → Matrix ι ι ℂ}

example {μ : Measure α} [IsProbabilityMeasure μ]
    (hA : ∀ᵐ x ∂μ, (A x).PosDef) (hi : Integrable A μ) :
    (∫ x, A x ∂μ).PosDef :=
  MAKH.matrix_average_posDef hA hi

example {μ : Measure α} [IsProbabilityMeasure μ]
    (hA : ∀ᵐ x ∂μ, (A x).PosDef) (hi : Integrable A μ)
    (hl : Integrable (fun x ↦ Real.log (A x).det.re) μ) :
    (∫ x, Real.log (A x).det.re ∂μ) ≤ Real.log (∫ x, A x ∂μ).det.re :=
  MAKH.matrix_log_det_average hA hi hl

example [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hA : ∀ x, (A x).PosDef) (hc : Continuous A) :
    (∫ x, Real.log (A x).det.re ∂μ) ≤ Real.log (∫ x, A x ∂μ).det.re :=
  MAKH.matrix_log_det_average_continuous μ hA hc

-- ma_elliptic_F.tex, L1447–1456, T = U(I+V).
example [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {U V : α → Matrix ι ι ℂ} (hA : ∀ x, (A x).PosDef)
    (hU : ∀ x, star (U x) * U x = 1) (hV : ∀ x, ‖V x‖ < 1)
    (cA : Continuous A) (cU : Continuous U) (cV : Continuous V) :
    (∫ x, Real.log (A x).det.re ∂μ) + 2 * (∫ x, Real.log ‖(1 + V x).det‖ ∂μ) ≤
      Real.log (∫ x, star (U x * (1 + V x)) * A x * (U x * (1 + V x)) ∂μ).det.re :=
  MAKH.matrix_log_det_pullback_average μ hA hU hV cA cU cV

end
