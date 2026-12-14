module

import MAKH

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

open MAKH MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ} {V : ℝ → M → ℝ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (p : M) (t : ℝ) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    ContDiffAt ℝ 1 (fun y : ℝ × E => V y.1 ((extChartAt 𝓘(ℝ,E) p).symm y.2)) (t,z) :=
  volume_chart_regular hd hJ hu hv p t hz
