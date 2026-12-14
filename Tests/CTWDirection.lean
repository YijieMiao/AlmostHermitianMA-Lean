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
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (p : M) (hp : ∀ x, η p ≤ η x) : 0 ≤ f p :=
  canonical_minimum hd hJ hu he p hp

variable [CompactSpace M] [ConnectedSpace M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (hc : Canonical n hw η f)
    {c : ℝ} (hf : ∀ p, f p = c) : f = 0 :=
  constant_range_zero hd hJ hu hc hf

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (hm : (∫ x, η x ∂μ) = 0)
    (hdiff : ∀ p, HasDerivAt
      (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) 0 0) : η = 0 :=
  normalized_direction_kernel hd hJ hu hv hm hdiff

omit [ConnectedSpace M] in
example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hωg : IsPositiveForm J ωg) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) :
    ∃ (V : ℝ → M → ℝ) (f : M → ℝ), VolumePath n hωg η V ∧ Canonical n hωg η f ∧
      Continuous f ∧ ∀ p, HasDerivAt
        (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (f p - ∫ q, f q ∂μ) 0 :=
  exists_normalized_deriv hd hJ hωg hu
