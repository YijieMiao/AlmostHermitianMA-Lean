module

public import MAKH.TwoPointMetric

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

open MAKH.TwoPoint MAKH.CTW

/-- The trace of the full perturbed form is exactly n plus the
linearization at the background, for arbitrary potentials. -/
theorem trace_identity (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) {φ f : M → ℝ} (hf : Canonical n hw φ f) :
    TraceDensity n hw hw φ (fun x => (n:ℝ) + f x) := by
  intro x
  have hJ := frame_square hj x (mem_extChartAt_target x)
  let j := inFrame J x (chartAt E x x)
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hw x) (center_type hw x)
    (center_positive hw x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hw x) T hT) hd
  apply (logVariation_iff_trace j hJ _ _ (center_skew hw x) (center_type hw x)
    (center_positive hw x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hJ (center_type hw x)) T hT e he _).mpr
  have hf' := (logVariation_iff_trace j hJ _ _ (center_skew hw x) (center_type hw x)
    (center_positive hw x) _ (direction_type _ hJ) T hT e he _).mp (hf x)
  dsimp only
  rw [hf',show (n:ℝ) = ∑ _i : Fin n, (1:ℝ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [potentialForm_apply,direction_apply,hT,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow]

theorem trace_lower (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {φ F f : M → ℝ} {b : ℝ} (hs : solution n hw hχ φ F b) (hf : Canonical n hw φ f) :
    ∀ x, -(n:ℝ) ≤ f x := by
  intro x
  have hJ := frame_square hj x (mem_extChartAt_target x)
  let j := inFrame J x (chartAt E x x)
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hw x) (center_type hw x)
    (center_positive hw x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hw x) T hT) hd
  have ht := (logVariation_iff_trace j hJ _ _ (center_skew hw x) (center_type hw x)
    (center_positive hw x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hJ (center_type hw x)) T hT e he _).mp
      (trace_identity hd hj hw hf x)
  dsimp only at ht
  have hh : 0 ≤ (n:ℝ)+f x := by
    rw [ht]
    refine Finset.sum_nonneg fun i _ => (hs.2.2.1 x _ ?_).le
    exact fun hz => e.orthonormal.ne_zero _ (T.injective (hz.trans (map_zero T).symm))
  linarith only [hh]

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

/-- The drift is chosen before the potential. In the notation of
the paper the field below is twice the drift Z₀. -/
theorem laplace_lower (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {χ : TwoField E M} {hχ : IsPositiveForm J χ}
      {φ F : M → ℝ} {b : ℝ}, solution n hw hχ φ F b → ∀ x,
      -laplaceBeltrami I₀ φ x ≤ 2*(n:ℝ) + L*‖mgradient I₀ φ x‖ := by
  obtain ⟨W,hW,he⟩ := continuous_trace_drift hd hj hw (center_bilinear hg)
  have hnorm : Continuous fun x => ‖W x‖ := by
    have h := Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x)
      (b:=id) hW hW
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hnorm.continuousOn
  refine ⟨‖W p‖,norm_nonneg _,?_⟩
  intro χ hχ φ F b hs x
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hj hw φ).exists
  have hw' := ((le_abs_self _).trans (abs_real_inner_le_norm (mgradient I₀ φ x) (W x))).trans
    (mul_le_mul_of_nonneg_left (hp (mem_univ x)) (norm_nonneg _))
  linarith only [trace_lower hd hj hs hf x, he φ f hs.1 hf x,hw']

end MAKH.Abp
