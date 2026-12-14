module

public import MAKH.CTWSolveTransport

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace MAKH.CTW

/-- A single positive scalar corrects the Haar normalization for every
integrand, for an arbitrary linear change of coordinates. -/
theorem haar_change {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃L[ℝ] F) :
    ∃ d : ℝ, 0 < d ∧ ∀ f : F → ℝ, (∫ w, d * f (L w) ∂μ) = ∫ z, f z := by
  let c := Measure.addHaarScalarFactor (μ.map L) (volume : Measure F)
  have hc : 0 < (c : ℝ) :=
    NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)
  have he : μ.map L = c • (volume : Measure F) := Measure.isAddLeftInvariant_eq_smul _ _
  have hm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  refine ⟨(c : ℝ)⁻¹, inv_pos.mpr hc, fun f ↦ ?_⟩
  rw [integral_const_mul, ← hm.integral_map f, he, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [LindelofSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- After the two density corrections, integration on the chart equals
Lebesgue integration in the chosen Euclidean coordinates. -/
theorem integral_of_chart_test (p : M) (L : E ≃L[ℝ] F₀) (V : Opens F₀)
    (ht : MapsTo L.symm V (extChartAt I₀ p).target) (φ : 𝓓(V, ℝ)) {c : ℝ}
    (hL : ∀ f : F₀ → ℝ, (∫ w, c * f (L w) ∂(Module.finBasis ℝ E).addHaar) = ∫ z, f z)
    (ψ : M → ℝ) (hzero : ∀ q ∉ (chartAt E p).source, ψ q = 0)
    (hdensity : ∀ q ∈ (chartAt E p).source,
        chartVolumeDensity (I := I₀) p q * ψ q = c * φ (L (extChartAt I₀ p q)))
    (v : M → ℝ) :
    (∫ q, ψ q * v q ∂μ₀) =
      ∫ z in (V : Set F₀), φ z * v ((extChartAt I₀ p).symm (L.symm z)) := by
  let C := extChartAt I₀ p
  let F := fun z : F₀ ↦ φ z * v (C.symm (L.symm z))
  let μ := (Module.finBasis ℝ E).addHaar
  have hs : MeasurableSet (chartAt E p).source := (chartAt E p).open_source.measurableSet
  have ht' : MeasurableSet C.target := by
    simpa [C, extChartAt_target] using (chartAt E p).open_target.measurableSet
  have him : C '' (chartAt E p).source = C.target := by
    rw [← extChartAt_source I₀ p]
    exact C.image_source_eq_target
  have hsupport (z : F₀) (hz : φ z ≠ 0) : z ∈ (V : Set F₀) :=
    φ.tsupport_subset (subset_tsupport _ hz)
  have hcarrier (y : E) (hy : y ∉ C.target) : φ (L y) = 0 := by
    by_contra h
    have h' := ht (hsupport _ h)
    rw [L.symm_apply_apply] at h'
    exact hy h'
  calc
    _ = ∫ q in (chartAt E p).source, ψ q * v q ∂μ₀ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun q hq ↦ by rw [hzero q hq, zero_mul])).symm
    _ = ∫ y in C.target, chartVolumeDensity (I := I₀) p (C.symm y) •
          (ψ (C.symm y) * v (C.symm y)) ∂μ := by
      rw [← him]
      exact setIntegral_riemannianVolume_of_subset (I := I₀) (α := p)
        (Set.Subset.refl _) hs (fun q ↦ ψ q * v q)
    _ = ∫ y in C.target, c * F (L y) ∂μ := by
      refine setIntegral_congr_fun ht' ?_
      intro y hy
      have hh : C.symm y ∈ (chartAt E p).source := by
        rw [← extChartAt_source I₀ p]
        exact C.map_target hy
      simp only [smul_eq_mul, F, L.symm_apply_apply]
      rw [← mul_assoc, hdensity _ hh, (extChartAt I₀ p).right_inv hy, mul_assoc]
    _ = ∫ y, c * F (L y) ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ by simp [F, hcarrier y hy])
    _ = ∫ z, F z := hL _
    _ = ∫ z in (V : Set F₀), F z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
        have h : φ z = 0 := Classical.byContradiction fun h ↦ hz (hsupport z h)
        simp [F, h])).symm

end MAKH.CTW
