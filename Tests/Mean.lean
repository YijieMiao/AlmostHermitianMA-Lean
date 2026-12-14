module

import MAKH

open MeasureTheory
example {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ] (v : C(M, ℝ)) :
    let w := v - ContinuousMap.const M (∫ x, v x ∂μ)
    (∫ x, w x ∂μ) = 0 ∧ ‖w-v‖ ≤ ‖v‖ ∧ |‖w‖ - ‖v‖| ≤ ‖v‖ :=
  MAKH.zero_mean μ v

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (u : E → ℝ) (c : ℝ) :
    MAKH.Chart.complexHessian J (fun x => u x - c) = MAKH.Chart.complexHessian J u :=
  (MAKH.Chart.shift J u c).2.2
