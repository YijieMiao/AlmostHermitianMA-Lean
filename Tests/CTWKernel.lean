module

import MAKH

open Filter Set Topology Metric Module Bundle MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

example (J : E → E →L[ℝ] E) (u : E → ℝ) (z X Y : E) :
    direction J u z X Y = complexHessian J u z X Y :=
  direction_apply J u z X Y

example (J : E → E →L[ℝ] E) (u : E → ℝ) (z X Y : E) :
    direction J u z X Y = -direction J u z Y X :=
  direction_skew J u z X Y

example {J : E → E →L[ℝ] E} (u : E → ℝ) {z : E}
    (hjj : ∀ X, J z (J z X) = -X) (X Y : E) :
    direction J u z (J z X) (J z Y) = direction J u z X Y :=
  direction_type u hjj X Y

variable [FiniteDimensional ℝ E]

example (hd : finrank ℝ E = 2*n)
    {J : E → E →L[ℝ] E} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 2 u z)
    (hJ : DifferentiableAt ℝ J z) (hjj : ∀ X, J z (J z X) = -X) (A : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (J z X) (J z Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (J z X))
    {r : ℝ} (hr : 0 ≤ r)
    (he : LogVariation n A (direction J u z) ha (direction_skew J u z) r)
    {k K D : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hl : ∀ X, k * ‖X‖ ^ 2 ≤ A X (J z X))
    (hh : ∀ X, A X (J z X) ≤ K * ‖X‖ ^ 2)
    (hD : ‖fderiv ℝ J z‖ ≤ D) :
    SubsolutionAt u K⁻¹ ((2*n : ℝ)*k⁻¹) ((n : ℝ)*(D*(k⁻¹+k⁻¹))) z :=
  variation_subsolution hd hu hJ hjj A ha ht hp hr he hk hK hl hh hD

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  {η f : M → ℝ} {hw : IsPositiveForm J ωg}

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hωg : IsPositiveForm J ωg) (η : M → ℝ) :
    ∃! f : M → ℝ, Canonical n hωg η f :=
  exists_unique_canonical hd hJ hωg η

example (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η)
    (he : Canonical n hw η f) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    LogVariation n (inFrameForm ωg p z) (direction (inFrame J p) (localPotential E η p) z)
      (form_skew hw p z) (direction_skew _ _ _) (f ((extChartAt 𝓘(ℝ,E) p).symm z)) :=
  canonical_chart hJ hu he p hz

example [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (hf : ∀ x, 0 ≤ f x) : ∃ c : ℝ, ∀ x, η x = c :=
  canonical_maximum hd hJ hu he hf

example [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η 0)
    (hm : (∫ x, η x ∂μ) = 0) : η = 0 :=
  normalized_kernel hd hJ hu he hm

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (c : ℝ) : Canonical n hω (fun _ => c) 0 :=
  canonical_constant hd hJ hω c

example [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) :
    Canonical n hω η 0 ↔ ∃ c : ℝ, ∀ x, η x = c :=
  kernel_iff_constant hd hJ hω hu

example [CompactSpace M] [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (hf : ∀ x, 0 ≤ f x) : f = 0 :=
  nonnegative_range_zero hd hJ hu he hf

example (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    {K : ℝ} (hK : 0 < K) (h : ∀ v, ‖T.symm v‖ ^ 2 ≤ K * ‖v‖ ^ 2) (v : E) :
    K⁻¹ * ‖v‖ ^ 2 ≤ ∑ i, ⟪v,T (e i)⟫ ^ 2 :=
  frame_rank T e hK h v

omit [FiniteDimensional ℝ E] in
example {J' : E → E →L[ℝ] E} {z : E} {D : ℝ}
    (hd : ‖fderiv ℝ J' z‖ ≤ D) (X : E) :
    ‖drift 0 J' z X‖ ≤ D * (‖X‖ ^ 2 + ‖J' z X‖ ^ 2) :=
  drift_bound hd X

example (J' : E → E →L[ℝ] E) (u : E → ℝ) (z : E) :
    direction J' u z = localForm J' (fun _ => 0) u z := rfl

example : Canonical n hw η f ↔
    ∀ p : M, LogVariation n (atCenter ωg p)
      (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
      (center_skew hw p) (direction_skew _ _ _) (f p) := Iff.rfl
