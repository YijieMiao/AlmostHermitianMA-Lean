module

public import MAKH.CTWLinearization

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

/-- Minimum test for the true scalar derivative of the top volume. -/
theorem canonical_minimum (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (he : Canonical n hw η f)
    (p : M) (hp : ∀ x, η p ≤ η x) : 0 ≤ f p := by
  have hj := frame_square hJ p (mem_extChartAt_target p)
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj (atCenter ωg p) (center_skew hw p)
    (center_type hw p) (center_positive hw p)
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T)
    (frameJ_orthogonal _ hj _ (center_skew hw p) T hT) hd
  have hm : IsLocalMin (localPotential E η p) (chartAt E p p) := by
    refine Eventually.of_forall fun x => ?_
    change η ((chartAt E p).symm (chartAt E p p)) ≤ η ((chartAt E p).symm x)
    rw [(chartAt E p).left_inv (mem_chart_source E p)]
    exact hp _
  have hc := (chartAt E p).open_target.contDiffOn_iff.mp
    (potential_smoothOn hu p (Subset.refl _)) ((chartAt E p).map_source (mem_chart_source E p))
  rw [(logVariation_iff_trace _ hj (atCenter ωg p) _ (center_skew hw p)
    (center_type hw p) (center_positive hw p) _ (direction_type _ hj) T hT e hb _).mp (he p)]
  exact Finset.sum_nonneg fun _ _ => by
    rw [direction_apply]
    exact complexHessian_nonneg hj hc (frame_differentiable hJ p) hm _

variable [CompactSpace M] [ConnectedSpace M]

theorem constant_range_zero (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η) (hc : Canonical n hw η f)
    {c : ℝ} (hf : ∀ p, f p = c) : f = 0 := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
  have h := canonical_minimum hd hJ hu hc p (fun x => hp (mem_univ x))
  exact nonnegative_range_zero hd hJ hu hc fun x => by rw [hf x, ← hf p]; exact h

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsProbabilityMeasure μ]

/-- The directional derivative of the normalized map has trivial kernel on
mean-zero potentials for any probability law, without a Gauduchon choice. -/
theorem normalized_direction_kernel (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (hm : (∫ x, η x ∂μ) = 0)
    (hdiff : ∀ p, HasDerivAt
      (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) 0 0) : η = 0 := by
  obtain ⟨f,hc⟩ := (exists_unique_canonical hd hJ hw η).exists
  have hfall : ∀ p, f p = ∫ q, f q ∂μ := fun p =>
    sub_eq_zero.mp (((normalized_deriv (μ := μ) hd hJ hu hv hc).2 p).unique (hdiff p))
  have hu' : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η := hu.of_le (by norm_num)
  rw [constant_range_zero hd hJ hu' hc hfall] at hc
  exact normalized_kernel hd hJ hu' hc hm

omit [ConnectedSpace M] in
/-- Joint existence of the actual path and its continuous scalar first variation. -/
theorem exists_normalized_deriv (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hωg : IsPositiveForm J ωg) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) :
    ∃ (V : ℝ → M → ℝ) (f : M → ℝ), VolumePath n hωg η V ∧ Canonical n hωg η f ∧
      Continuous f ∧ ∀ p, HasDerivAt
        (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (f p - ∫ q, f q ∂μ) 0 := by
  obtain ⟨f,hc⟩ := (exists_unique_canonical hd hJ hωg η).exists
  obtain ⟨V,hv⟩ := (exists_unique_volumePath hd hJ hωg η).exists
  exact ⟨V,f,hv,hc,normalized_deriv hd hJ hu hv hc⟩

end MAKH.CTW
