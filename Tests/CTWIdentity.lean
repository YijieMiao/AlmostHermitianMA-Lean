module

import MAKH

open Bundle Module Filter Set Topology ExteriorAlgebra
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

example (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) :
    Commute (realWedge A ha) (realWedge H hh) :=
  realWedge_commute A H ha hh

example (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) (t : ℝ) :
    realWedge (A + t • H) (line_skew ha hh t) =
      realWedge A ha + t • realWedge H hh :=
  realWedge_line A H ha hh t

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) :
    Canonical n hw η f ↔ ∀ p : M,
      (n : ℝ) • (realWedge (atCenter ωg p) (center_skew hw p) ^ (n-1) *
        realWedge (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
          (direction_skew _ _ _)) =
      f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n :=
  canonical_iff_wedge hd hJ
