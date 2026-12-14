module

public import MAKH.CTWVolume
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Passing from a local one-parameter expression to differentiation
of its mass in a finite reference measure. -/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {M : Type*} [TopologicalSpace M] {V : ℝ → M → ℝ}

private theorem regularity_of_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M]
    (hc : ∀ p : M, ∀ t : ℝ, ∀ z ∈ (extChartAt 𝓘(ℝ,E) p).target,
      ContDiffAt ℝ 1 (fun y : ℝ × E => V y.1 ((extChartAt 𝓘(ℝ,E) p).symm y.2)) (t,z))
    (p : M) (t : ℝ) :
    ContinuousAt (fun y : ℝ × M => V y.1 y.2) (t,p) ∧
    ContinuousAt (fun y : ℝ × M => deriv (fun r => V r y.2) y.1) (t,p) ∧
    DifferentiableAt ℝ (fun r => V r p) t := by
  let c := chartAt E p
  let F := fun y : ℝ × E => V y.1 (c.symm y.2)
  let G := fun y : ℝ × M => (y.1,c y.2)
  have hcp : p ∈ c.source := mem_chart_source E p
  have hGF : ContinuousAt G (t,p) :=
    continuousAt_fst.prodMk ((c.continuousAt hcp).comp continuousAt_snd)
  have hsrc : ∀ᶠ y : ℝ × M in 𝓝 (t,p), y.2 ∈ c.source :=
    continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hcp)
  have hreg (y : ℝ × M) (hy : y.2 ∈ c.source) : ContDiffAt ℝ 1 F (G y) := by
    have ht : c y.2 ∈ (extChartAt 𝓘(ℝ,E) p).target := by
      simpa [mfld_simps,c] using c.map_source hy
    exact hc p y.1 _ ht
  have hh (y : ℝ × M) (hy : y.2 ∈ c.source) :
      HasDerivAt (fun r => V r y.2) (fderiv ℝ F (G y) (1,0)) y.1 := by
    have hγ : HasDerivAt (fun r => (r,c y.2)) (1,0) y.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h := (hreg y hy).differentiableAt_one.hasFDerivAt.comp_hasDerivAt y.1 hγ
    have he : F ∘ (fun r => (r,c y.2)) = (fun r => V r y.2) := by
      ext r
      exact congrArg (V r) (c.left_inv hy)
    rwa [he] at h
  have hc' := hreg (t,p) hcp
  refine ⟨?_,?_,(hh (t,p) hcp).differentiableAt⟩
  · apply (hc'.continuousAt.comp hGF).congr
    filter_upwards [hsrc] with y hy
    exact congrArg (V y.1) (c.left_inv hy)
  have hd := (hc'.fderiv_right (m := 0) (by simp)).continuousAt.comp hGF
  apply (hd.clm_apply (continuousAt_const (y := ((1 : ℝ),(0 : E))))).congr
  filter_upwards [hsrc] with y hy
  exact (hh y hy).deriv.symm

theorem mass_deriv_of_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M → ℝ}
    (hc : ∀ p : M, ∀ t : ℝ, ∀ z ∈ (extChartAt 𝓘(ℝ,E) p).target,
      ContDiffAt ℝ 1 (fun y : ℝ × E => V y.1 ((extChartAt 𝓘(ℝ,E) p).symm y.2)) (t,z))
    (hf : ∀ p, HasDerivAt (fun r => V r p) (f p) 0) :
    Continuous f ∧ HasDerivAt (fun t => ∫ p, V t p ∂μ) (∫ p, f p ∂μ) 0 := by
  let D := fun r p => deriv (fun s => V s p) r
  have hV : Continuous (fun y : ℝ × M => V y.1 y.2) :=
    continuous_iff_continuousAt.mpr fun y => (regularity_of_charts hc y.2 y.1).1
  have hD : Continuous (fun y : ℝ × M => D y.1 y.2) :=
    continuous_iff_continuousAt.mpr fun y => (regularity_of_charts hc y.2 y.1).2.1
  have hVt (t : ℝ) : Continuous (V t) := hV.comp (continuous_const.prodMk continuous_id)
  have h0 : D 0 = f := funext fun p => (hf p).deriv
  have hfc : Continuous (D 0) := hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hD.continuousOn
  rw [← h0]
  refine ⟨hfc, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := V) (F' := D)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (hVt t).aestronglyMeasurable)
    ((hVt 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hfc.aestronglyMeasurable ?_ (integrable_const K) ?_).2⟩
  · exact Eventually.of_forall fun p t ht => hK (t,p) ⟨ht, mem_univ _⟩
  · exact Eventually.of_forall fun p t _ => (regularity_of_charts hc p t).2.2.hasDerivAt

end MAKH.CTW
