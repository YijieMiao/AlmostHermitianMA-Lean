module

public import MAKH.CTWSolveTransport
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public section

noncomputable section

open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold ENNReal InnerProductSpace

namespace MAKH.CTW

section Linear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d

/-- An arbitrary linear chart change transports the coordinate Haar measure
to a constant multiple of Euclidean volume. -/
theorem chart_haar_factor (L : E ≃L[ℝ] F₀) :
    ∃ c : ℝ≥0∞, Measure.map L (Module.finBasis ℝ E).addHaar = c • volume := by
  rw [Module.Basis.map_addHaar]
  let μ := ((Module.finBasis ℝ E).map L.toLinearEquiv).addHaar
  have h := Measure.isAddLeftInvariant_eq_smul μ volume
  rw [ENNReal.smul_def] at h
  exact ⟨_,h⟩

private theorem rellich_bound (L : E ≃L[ℝ] F₀)
    (V : Opens F₀) (ρ : F₀ → ℝ) (hρ : ∀ z, 0 ≤ ρ z) (B : ℝ)
    (hB : ∀ z ∈ V, ρ z ≤ B) (c : ℝ≥0∞)
    (hc : Measure.map L (Module.finBasis ℝ E).addHaar = c • volume)
    (f : F₀ → ℝ) (v : Lp ℝ 2 (volume.restrict (V : Set F₀)))
    (hv : v =ᵐ[volume.restrict (V : Set F₀)] f) :
    (∫ z in L ⁻¹' (V : Set F₀), ρ (L z) * ‖f (L z)‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar)
      ≤ c.toReal * B * ‖v‖^2 := by
  have hm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hi : Integrable (fun z => ‖v z‖^2) (volume.restrict (V : Set F₀)) :=
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hle : (∫ z in (V : Set F₀), ρ z * ‖f z‖^2) ≤ B*‖v‖^2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq v,← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
    · filter_upwards with z
      exact mul_nonneg (hρ z) (sq_nonneg _)
    · filter_upwards [ae_restrict_mem V.isOpen.measurableSet,hv] with z hz he
      exact (mul_le_mul_of_nonneg_right (hB z hz) (sq_nonneg ‖f z‖)).trans_eq (by rw [he])
  rw [← hm.setIntegral_map (fun z => ρ z*‖f z‖^2),hc,Measure.restrict_smul,
    integral_smul_measure,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg

end Linear

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Local L² control on a chart for arbitrary measurable representatives.
The comparison constant is chosen before both L² functions. -/
theorem local_rellich_comparison (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀)
    (hp : L (extChartAt I₀ p p) ∈ Ω) (ht : MapsTo L.symm Ω (extChartAt I₀ p).target) :
    ∃ (U : Opens M) (V : Opens F₀) (C : ℝ), p ∈ U ∧
      IsCompact (closure (V : Set F₀)) ∧ closure (V : Set F₀) ⊆ Ω ∧ 0 < C ∧
      ∀ (u : Lp ℝ 2 μ₀) (v : Lp ℝ 2 (volume.restrict (V : Set F₀))),
        (v =ᵐ[volume.restrict (V : Set F₀)] (fun z => u ((extChartAt I₀ p).symm (L.symm z)))) →
        (∫ x in (U : Set M), ‖u x‖ ^ 2 ∂μ₀) ≤ C * ‖v‖ ^ 2 := by
  let τ := extChartAt I₀ p
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hp)
  let V : Opens F₀ := ⟨ball (L (τ p)) r,isOpen_ball⟩
  have hcl : closure (V : Set F₀) ⊆ closedBall (L (τ p)) r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hK : IsCompact (closure (V : Set F₀)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl
  have hv : closure (V : Set F₀) ⊆ Ω := hcl.trans hsub
  have hv' : (V : Set F₀) ⊆ Ω := subset_closure.trans hv
  let U : Opens M := ⟨τ.source ∩ τ ⁻¹' (L ⁻¹' (V : Set F₀)),
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (V.isOpen.preimage L.continuous)⟩
  have hus : (U : Set M) ⊆ (chartAt E p).source := by
    rw [← extChartAt_source (I := I₀)]
    exact inter_subset_left
  have him : τ '' (U : Set M) = L ⁻¹' (V : Set F₀) := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq.2
    · intro hy
      have hy' : y ∈ τ.target := by
        simpa only [L.symm_apply_apply] using ht (hv' hy)
      exact ⟨τ.symm y,⟨τ.map_target hy',by rw [mem_preimage,τ.right_inv hy'];exact hy⟩,
        τ.right_inv hy'⟩
  let ρ := fun z => chartVolumeDensity (I := I₀) p (τ.symm (L.symm z))
  have hρ (z) : 0 ≤ ρ z := chartVolumeDensity_nonneg _ _
  have hρc : ContinuousOn ρ (closure (V : Set F₀)) := by
    have : IsManifold I₀ (0 + 1) M := by simpa using (inferInstance : IsManifold I₀ 1 M)
    have : IsContMDiffRiemannianBundle I₀ 0 E (fun x : M => TangentSpace I₀ x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    have hs : ContinuousOn (fun z => τ.symm (L.symm z)) (closure (V : Set F₀)) :=
      (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn
        (fun _ hz => ht (hv hz))
    refine (contMDiffOn_chartVolumeDensity (I := I₀) (n := 0) p).continuousOn.comp hs ?_
    intro z hz
    simpa only [τ,TangentBundle.trivializationAt_baseSet,extChartAt_source] using τ.map_target (ht (hv hz))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hρc
  obtain ⟨c,hc⟩ := chart_haar_factor L
  refine ⟨U,V,|c.toReal * B|+1,⟨mem_extChartAt_source p,mem_ball_self hr⟩,hK,hv,
    by positivity,?_⟩
  intro u v hvu
  rw [setIntegral_riemannianVolume_of_subset hus U.isOpen.measurableSet]
  change (∫ y in τ '' (U : Set M), chartVolumeDensity (I := I₀) p (τ.symm y) •
    ‖u (τ.symm y)‖^2 ∂(Module.finBasis ℝ E).addHaar) ≤ _
  rw [him]
  have hbound (z) (hz : z ∈ V) : ρ z ≤ B :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB z (subset_closure hz))
  have h := rellich_bound L V ρ hρ B hbound c hc _ v hvu
  simp only [ρ,L.symm_apply_apply] at h
  simp only [smul_eq_mul]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)) (sq_nonneg _))

end Chart

end MAKH.CTW
