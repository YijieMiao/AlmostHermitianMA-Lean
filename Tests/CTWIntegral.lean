module

import MAKH

open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

open MAKH MAKH.CTW

variable {M : Type*} [TopologicalSpace M] {V : ℝ → M → ℝ}

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → ℝ}
    (hc : ∀ p : M, ∀ t : ℝ, ∀ z ∈ (extChartAt 𝓘(ℝ,E) p).target,
      ContDiffAt ℝ 1 (fun y : ℝ × E => V y.1 ((extChartAt 𝓘(ℝ,E) p).symm y.2)) (t,z))
    (hf : ∀ p, HasDerivAt (fun r => V r p) (f p) 0) :
    Continuous f ∧ HasDerivAt (fun t => ∫ p, V t p ∂μ) (∫ p, f p ∂μ) 0 :=
  mass_deriv_of_charts (E := E) hc hf
