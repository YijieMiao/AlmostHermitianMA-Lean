module

import MAKH

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ} {V : ℝ → M → ℝ}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsProbabilityMeasure μ]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (hc : Canonical n hw η f) :
    Continuous f ∧ ∀ p, HasDerivAt
      (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (f p - ∫ q, f q ∂μ) 0 :=
  normalized_deriv hd hJ hu hv hc
