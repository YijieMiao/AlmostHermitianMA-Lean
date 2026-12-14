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

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    Continuous (fun q : ℝ × M => V q.1 q.2) :=
  volumePath_continuous hd hJ hu hv

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsProbabilityMeasure μ]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ p, 0 < V t p) ∧ (0 < ∫ q, V t q ∂μ) ∧
      (∫ p, Real.exp (Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) ∂μ) = 1 :=
  normalized_mass hd hJ hu hv

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    (∫ p, deriv (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) 0 ∂μ) = 0 :=
  normalized_tangent hd hJ hu hv
