module

import MAKH

open Bundle Module Filter Set Topology Matrix
open scoped Manifold ContDiff ComplexOrder RealInnerProductSpace

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {η f : M → ℝ} {V : ℝ → M → ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hω : IsPositiveForm J ωg) (η : M → ℝ) : ∃! V : ℝ → M → ℝ, VolumePath n hω η V :=
  exists_unique_volumePath hd hJ hω η

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hv : VolumePath n hw η V) (p : M) : V 0 p = 1 :=
  volumePath_zero hd hJ hv p

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hv : VolumePath n hw η V) (hc : Canonical n hw η f) (p : M) :
    HasDerivAt (fun t => V t p) (f p) 0 :=
  volumePath_deriv hd hJ hv hc p

example (hJ : IsComplexField J) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η)
    (hv : VolumePath n hw η V) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (t : ℝ) :
    realWedge (inFrameForm ωg p z + t • direction (inFrame J p) (localPotential E η p) z)
      (line_skew (form_skew hw p z) (direction_skew _ _ _) t) ^ n =
      V t ((extChartAt 𝓘(ℝ,E) p).symm z) • realWedge (inFrameForm ωg p z)
        (form_skew hw p z) ^ n :=
  volumePath_chart hJ hu hv p hz t

example : VolumePath n hw η V ↔
    ∀ (t : ℝ) (p : M), realWedge (atCenter ωg p +
      t • direction (inFrame J p) (localPotential E η p) (chartAt E p p))
      (line_skew (center_skew hw p) (direction_skew _ _ _) t) ^ n =
      V t p • realWedge (atCenter ωg p) (center_skew hw p) ^ n := Iff.rfl
