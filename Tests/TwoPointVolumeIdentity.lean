module

import MAKH
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open MAKH MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.AH MAKH.Intrinsic MAKH.GeoPath
variable {n : ℕ} {J : EndField E M} {χ : TwoField E M}

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hχ : IsPositiveForm J χ) {a : M} {s : Set M} (hs : s ⊆ (chartAt E a).source)
    (hs' : MeasurableSet s) (f : M → ℝ) :
    (∫ x in s, f x ∂metricVolume (chiMetric hj hχ)) =
      ∫ y in (extChartAt I₀ a) '' s,
        exteriorDensity hd hχ a ((extChartAt I₀ a).symm y) * f ((extChartAt I₀ a).symm y)
        ∂(Module.finBasis ℝ E).addHaar := integral_exterior hd hj hχ hs hs' f

