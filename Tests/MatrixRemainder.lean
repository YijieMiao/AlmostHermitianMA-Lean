module

import MAKH

open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The quadratic remainder in ma_elliptic_F.tex, L1462–1467.
example {V : Matrix ι ι ℂ} (hV : ‖V‖ ≤ 1 / 2) :
    |Real.log ‖(1 + V).det‖ - V.trace.re| ≤ 4 * Fintype.card ι * ‖V‖ ^ 2 :=
  MAKH.matrix_log_det_remainder hV

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [CompactSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

example {V : α → Matrix ι ι ℂ} {r : ℝ} (hc : Continuous V)
    (hmean : (∫ x, V x ∂μ) = 0) (hV : ∀ x, ‖V x‖ ≤ r) (hr : r ≤ 1 / 2) :
    |∫ x, Real.log ‖(1 + V x).det‖ ∂μ| ≤ 4 * Fintype.card ι * r ^ 2 :=
  MAKH.matrix_log_det_average_remainder hc hmean hV hr

-- The determinant deficit in Section 3.2 after fixing the geometric data.
example {A U V : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    {r c ω : ℝ} (hB : B.PosDef) (hc : 0 < c)
    (hA : ∀ x, (A x).PosDef) (hU : ∀ x, star (U x) * U x = 1)
    (cA : Continuous A) (cU : Continuous U) (cV : Continuous V)
    (hmean : (∫ x, V x ∂μ) = 0) (hV : ∀ x, ‖V x‖ ≤ r) (hr : r ≤ 1 / 2)
    (hmod : ∀ x, Real.log B.det.re - Real.log (A x).det.re ≤ ω) :
    let T := fun x ↦ U x * (1 + V x)
    let N := ∫ x, star (T x) * A x * T x ∂μ
    N.PosDef ∧ Real.log ((c • B).det.re / N.det.re) ≤
      Fintype.card ι * (c - 1) + ω + 8 * Fintype.card ι * r ^ 2 :=
  MAKH.matrix_pullback_det_deficit hB hc hA hU cA cU cV hmean hV hr hmod

-- Combine Lemma 3.3's matrix data with the Loewner comparison in Lemma 3.4.
example {A U V : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    {r c ω L : ℝ} (hB : B.PosDef) (hc : 0 < c)
    (hA : ∀ x, (A x).PosDef) (hU : ∀ x, star (U x) * U x = 1)
    (cA : Continuous A) (cU : Continuous U) (cV : Continuous V)
    (hmean : (∫ x, V x ∂μ) = 0) (hV : ∀ x, ‖V x‖ ≤ r) (hr : r ≤ 1 / 2)
    (hmod : ∀ x, Real.log B.det.re - Real.log (A x).det.re ≤ ω) :
    let T := fun x ↦ U x * (1 + V x)
    let N := ∫ x, star (T x) * A x * T x ∂μ
    let δ := Fintype.card ι * (c - 1) + ω + 8 * Fintype.card ι * r ^ 2
    N ≤ c • B → c • B ≤ L • (1 : Matrix ι ι ℂ) →
      0 ≤ c • B - N ∧ c • B - N ≤ δ • (c • B) ∧
        δ • (c • B) ≤ (δ * L) • (1 : Matrix ι ι ℂ) := by
  intro T N δ hNB hL
  have h : N.PosDef ∧ Real.log ((c • B).det.re / N.det.re) ≤ δ :=
    MAKH.matrix_pullback_det_deficit hB hc hA hU cA cU cV hmean hV hr hmod
  have hδ := (MAKH.matrix_log_det_ratio_nonneg h.1 hNB).trans h.2
  have hlog := h.2
  rw [Real.log_div (Complex.pos_iff.mp (hB.smul hc).det_pos).1.ne'
    (Complex.pos_iff.mp h.1.det_pos).1.ne'] at hlog
  exact MAKH.matrix_gap_le_smul h.1 hNB hδ hlog hL
