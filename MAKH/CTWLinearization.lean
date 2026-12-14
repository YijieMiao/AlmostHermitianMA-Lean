module

public import MAKH.CTWRegular
public import MAKH.CTWIntegral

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
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsProbabilityMeasure μ]

/-- For an arbitrary reference probability the first variation includes a mean term.
No cancellation property of Gauduchon metrics is needed here. -/
theorem normalized_deriv (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (hc : Canonical n hw η f) :
    Continuous f ∧ ∀ p, HasDerivAt
      (fun t => Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (f p - ∫ q, f q ∂μ) 0 := by
  obtain ⟨hfc,hm⟩ := mass_deriv_of_charts (μ := μ) (E := E) (V := V)
    (fun p t _ hz => volume_chart_regular hd hJ hu hv p t hz)
    (volumePath_deriv hd hJ hv hc)
  have h0 := volumePath_zero hd hJ hv
  have hm0 : (∫ p, V 0 p ∂μ) = 1 := by simp [h0]
  refine ⟨hfc, fun p => ?_⟩
  simpa [h0] using!
    ((volumePath_deriv hd hJ hv hc p).log (by simp [h0])).sub (hm.log (by simp [hm0]))

end MAKH.CTW
