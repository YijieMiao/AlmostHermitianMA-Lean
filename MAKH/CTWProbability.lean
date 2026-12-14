module

public import MAKH.CTWIdentity

@[expose] public section

/-! The normalized log-volume variation of CTW §6, for a fixed direction. -/

noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ} {V : ℝ → M → ℝ}

theorem volumePath_continuous (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    Continuous (fun q : ℝ × M => V q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,p⟩
  let c := chartAt E p
  let F := fun y : ℝ × E => V y.1 (c.symm y.2)
  let G := fun y : ℝ × M => (y.1,c y.2)
  have hcp : p ∈ c.source := mem_chart_source E p
  have hGF : ContinuousAt G (t,p) :=
    continuousAt_fst.prodMk ((c.continuousAt hcp).comp continuousAt_snd)
  have hsrc : ∀ᶠ y : ℝ × M in 𝓝 (t,p), y.2 ∈ c.source :=
    continuousAt_snd.preimage_mem_nhds (c.open_source.mem_nhds hcp)
  have hc : ContDiffAt ℝ 1 F (G (t,p)) :=
    volume_chart_regular hd hJ hu hv p t (mem_extChartAt_target p)
  apply (hc.continuousAt.comp hGF).congr
  filter_upwards [hsrc] with y hy
  exact congrArg (V y.1) (c.left_inv hy)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsProbabilityMeasure μ]

/-- The scalar ratios entering both logarithms are strictly positive
on a common time neighborhood and the normalized density has unit mass. -/
theorem normalized_mass (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ p, 0 < V t p) ∧ (0 < ∫ q, V t q ∂μ) ∧
      (∫ p, Real.exp (Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) ∂μ) = 1 := by
  have hV := volumePath_continuous hd hJ hu hv
  have h0 := volumePath_zero hd hJ hv
  have ht := (isCompact_univ (X := M)).eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun t p => 1/2 < V t p) (fun p _ =>
      hV.continuousAt.eventually (lt_mem_nhds (by simp [h0]; norm_num)))
  filter_upwards [ht] with t ht
  have hp (p : M) : 0 < V t p := lt_trans (by norm_num) (ht p (mem_univ _))
  have hc : Continuous (V t) := hV.comp (continuous_const.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hm : 0 < ∫ q, V t q ∂μ := by
    have h := integral_mono (integrable_const (1/2:ℝ)) hi (fun q => (ht q (mem_univ _)).le)
    simp only [integral_const,probReal_univ,one_smul] at h
    exact lt_of_lt_of_le (by norm_num) h
  refine ⟨hp,hm,?_⟩
  simp_rw [Real.exp_sub,Real.exp_log (hp _),Real.exp_log hm]
  rw [integral_div, div_self hm.ne']

/-- Every differential of the normalized map is tangent to the unit mass constraint. -/
theorem normalized_tangent (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V) :
    (∫ p, deriv (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) 0 ∂μ) = 0 := by
  obtain ⟨f,hc⟩ := (exists_unique_canonical hd hJ hw η).exists
  obtain ⟨hfc,hdiff⟩ := normalized_deriv (μ := μ) hd hJ hu hv hc
  have hi := hfc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  simp_rw [(hdiff _).deriv]
  rw [integral_sub hi (integrable_const _)]
  simp

end MAKH.CTW
