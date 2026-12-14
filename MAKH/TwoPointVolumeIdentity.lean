module

public import MAKH.TwoPointVolumeForm
public import MAKH.TwoPointMetric

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open _root_.Riemannian.Tensor
open MAKH.AH MAKH.Intrinsic MAKH.GeoPath
variable {n : ℕ} {J : EndField E M} {χ : TwoField E M}

/-- Absolute density of the exterior volume χ^n/n! in the chart frame. -/
def exteriorDensity (hd : finrank ℝ E = 2*n) (hχ : IsPositiveForm J χ)
    (a x : M) : ℝ :=
  let σ : Fin (n+n) ≃ Fin (finrank ℝ E) := finCongr ((two_mul n).symm.trans hd.symm)
  |wedgeEval (fun i => chartLocalFrame (I:=I₀) a (σ i) x)
    (realWedge (χ x) (hχ.2.1 x) ^ n)| / n.factorial

/-- The exterior density is exactly the metric density, with no free constant. -/
theorem chart_wedge_density (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hχ : IsPositiveForm J χ) (a x : M) :
    let ρ := exteriorDensity hd hχ a x
    let g := chiMetric hj hχ
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace I₀ p) := ⟨g.toRiemannianMetric⟩
    ρ = chartVolumeDensity (I:=I₀) a x := by
  intro ρ g h
  let σ : Fin (n+n) ≃ Fin (finrank ℝ E) := finCongr ((two_mul n).symm.trans hd.symm)
  let v := fun i => chartLocalFrame (I:=I₀) a (σ i) x
  have h' := wedge_density (E:=E) hd (J x) (hj.2 x)
    (χ x) (hχ.2.1 x) (hχ.2.2.1 x) (hχ.2.2.2 x) v
  refine h'.trans ?_
  rw [chartVolumeDensity_def,← Matrix.det_submatrix_equiv_self σ]
  refine congrArg (fun A => Real.sqrt (Matrix.det A)) (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, Matrix.submatrix_apply, chartGramMatrix_apply]
  rfl

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- On every chart the very same measure used in the ball estimate
integrates the exterior volume χ^n/n!. -/
theorem integral_exterior (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hχ : IsPositiveForm J χ) {a : M} {s : Set M} (hs : s ⊆ (chartAt E a).source)
    (hs' : MeasurableSet s) (f : M → ℝ) :
    (∫ x in s, f x ∂metricVolume (chiMetric hj hχ)) =
      ∫ y in (extChartAt I₀ a) '' s,
        exteriorDensity hd hχ a ((extChartAt I₀ a).symm y) * f ((extChartAt I₀ a).symm y)
        ∂(Module.finBasis ℝ E).addHaar := by
  have hdens := chart_wedge_density hd hj hχ a
  let g := chiMetric hj hχ
  let : RiemannianBundle (fun p : M ↦ TangentSpace I₀ p) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I₀ p) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  refine (setIntegral_riemannianVolume_of_subset (I:=I₀) hs hs' f).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg (· * f ((extChartAt I₀ a).symm y))
    (hdens ((extChartAt I₀ a).symm y)).symm

end MAKH.TwoPoint




