module

public import MAKH.CTWPath

@[expose] public section

/-!
# Admissibility follows from the unnormalized equation

A global minimum gives one positive point. The inertia cannot change on
a connected manifold when the top power is nonzero. This removes any
requirement that an implicit-function chart preserve positivity.
-/

noncomputable section

open Bundle Filter Topology Set Module Metric Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {J₀ : E → E →L[ℝ] E} {Ω : E → Tensor E} {u : E → ℝ}

private theorem diagonal_continuous {p : E × E} (hJ : ContDiffAt ℝ 1 J₀ p.1)
    (hω : ContinuousAt Ω p.1) (hu : ContDiffAt ℝ 2 u p.1) :
    ContinuousAt (fun q : E × E ↦ localForm J₀ Ω u q.1 q.2 (J₀ q.1 q.2)) p := by
  have hdc : ContDiffAt ℝ 1 (dc J₀ u) p.1 :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_comp hJ).neg
  have hD : ContinuousAt (fderiv ℝ (dc J₀ u) ∘ Prod.fst) p :=
    (hdc.fderiv_right (m := 0) (by simp)).continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (J₀ ∘ Prod.fst) p := hJ.continuousAt.comp continuousAt_fst
  have hw : ContinuousAt (Ω ∘ Prod.fst) p := hω.comp continuousAt_fst
  have hX : ContinuousAt (fun q : E × E ↦ q.2) p := continuousAt_snd
  have hY := hf.clm_apply hX
  have hZ := hf.clm_apply hY
  simp only [localForm_apply, complexHessian, type11, ddc]
  exact ((hw.clm_apply hX).clm_apply hY).add
    ((((((hD.clm_apply hX).clm_apply hY).sub ((hD.clm_apply hY).clm_apply hX)).add
      (((hD.clm_apply hY).clm_apply hZ).sub ((hD.clm_apply hZ).clm_apply hY))).div_const
        2).div_const 2)

variable [FiniteDimensional ℝ E]

private theorem positive_of_nonnegative (hd : finrank ℝ E = 2*n)
    (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (B : Tensor E) (hb : ∀ X Y, B X Y = -B Y X) (hB : ∀ X Y, B (j X) (j Y) = B X Y)
    (χ : Tensor E) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (j X) (j Y) = χ X Y) (hpχ : ∀ X, X ≠ 0 → 0 < χ X (j X))
    (hp : ∀ X, 0 ≤ B X (j X)) {c : ℝ} (hpos : 0 < c)
    (he : realWedge B hb ^ n = c • realWedge χ hs ^ n) :
    ∀ X, X ≠ 0 → 0 < B X (j X) := by
  obtain ⟨T,hT⟩ := exists_metric_frame j hjj χ hs htχ hpχ
  obtain ⟨e,he'⟩ := exists_adapted _ (frameJ_sq j hjj T)
    (frameJ_orthogonal j hjj χ hs T hT) hd
  have heq := (visc_realWedge_equation j hjj B hb hB T e he' χ hs htχ c).mp he
  have hn : (frameMatrix j B T e).det ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
      (frameMatrix_posDef j hjj χ hs htχ T e he' hpχ).det_pos.ne'
  have hpB := (visc_frameMatrix_posSemidef_iff j hjj B hb hB T e he').mpr hp
  intro X hX
  have hne : coordinates e (T.symm X) ≠ 0 := fun he0 ↦
    ((map_ne_zero_iff T.symm T.symm.injective).mpr hX)
      (coordinates_injective e (he0.trans (coordinates_zero e).symm))
  have hv := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (hpB.posDef_iff_det_ne_zero.mpr hn)).2 hne
  rw [frameMatrix_eval j hjj B hB T e he',T.apply_symm_apply] at hv
  exact (Complex.pos_iff.mp hv).1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {φ F : M → ℝ} {b : ℝ}

private theorem center_iff (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ) (p : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) (ωg : TwoField E M) :
    let q := (extChartAt 𝓘(ℝ,E) p).symm z
    (∀ X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) q X
      (inFrame J q (chartAt E q q) X)) ↔
    (∀ X, X ≠ 0 → 0 < localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z X
      (inFrame J p z X)) := by
  let q := (extChartAt 𝓘(ℝ,E) p).symm z
  have hq := mem_chart_source E q
  let T := fderiv ℝ (changeChart E p q) z
  have hi : Function.Injective T := change_injective p q hz hq
  have hs : Function.Surjective T := (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hi
  constructor
  · intro h X hX
    rw [change_potential p q hz hq hu hJ,change_intertwines p q hz hq]
    exact h (T X) ((map_ne_zero_iff T hi).mpr hX)
  · intro h Y hY
    obtain ⟨X,rfl⟩ := hs Y
    have ht := h X ((map_ne_zero_iff T hi).mp hY)
    rw [change_potential p q hz hq hu hJ,change_intertwines p q hz hq] at ht
    exact ht

variable [CompactSpace M] [ConnectedSpace M]

/-- The full scalar equation with positive right-hand side implies
admissibility, even before fixing the additive normalization. -/
theorem admissible_of_equation (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ)
    (he : ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ∀ p X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X) := by
  let A := potentialForm φ (inFrame J) (atCenter ωg)
  let j := fun p ↦ inFrame J p (chartAt E p p)
  let S := {p | ∀ X, X ≠ 0 → 0 < A p X (j p X)}
  let Q := fun p z X ↦ localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z X
    (inFrame J p z X)
  have hlocal (p : M) : ∀ᶠ q in 𝓝 p, q ∈ S ↔ ∀ X, X ≠ 0 → 0 < Q p (chartAt E p q) X := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    have ht : extChartAt 𝓘(ℝ,E) p q ∈ (extChartAt 𝓘(ℝ,E) p).target :=
      (extChartAt 𝓘(ℝ,E) p).map_source (by simpa [mfld_simps] using hq)
    have h := center_iff hJ hu p ht ωg
    dsimp only at h
    rw [(extChartAt 𝓘(ℝ,E) p).left_inv (by simpa [mfld_simps] using hq)] at h
    exact h
  have hc (p : M) := (chartAt E p).open_target.contDiffOn_iff.mp
    (potential_smoothOn hu p (Subset.refl _)) (mem_chart_target E p)
  have hct (p : M) (X : E) :
      ContinuousAt (fun z : E × E ↦ Q p z.1 z.2) (chartAt E p p,X) := by
    have ho : IsOpen (extChartAt 𝓘(ℝ,E) p).target := by
      simpa [mfld_simps] using (chartAt E p).open_target
    exact diagonal_continuous (p := (chartAt E p p,X))
      ((ho.contDiffOn_iff.mp (hJ.1 p) (mem_extChartAt_target p)).of_le (by simp))
      (ho.contDiffOn_iff.mp (hw.1 p) (mem_extChartAt_target p)).continuousAt (hc p)
  have ht (p : M) := (chartAt E p).continuousAt (mem_chart_source E p)
  have hop : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hnear : ∀ᶠ z in 𝓝 (chartAt E p p), ∀ X ∈ sphere (0:E) 1, 0 < Q p z X := by
      apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      intro X hX
      exact (hct p X).eventually (lt_mem_nhds (hp X (by intro h; simp [h] at hX)))
    filter_upwards [hlocal p,(ht p).eventually hnear] with q hq hn
    apply hq.mpr
    intro X hX
    let Y := ‖X‖⁻¹ • X
    have hY : Y ∈ sphere (0:E) 1 := by
      rw [mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hX
    have heq : ‖X‖ • Y = X := smul_inv_smul₀ (norm_ne_zero_iff.mpr hX) X
    rw [← heq]
    simp only [Q,map_smul,smul_apply,smul_eq_mul]
    exact mul_pos (norm_pos_iff.mpr hX) (mul_pos (norm_pos_iff.mpr hX) (hn Y hY))
  have hcl : IsClosed S := by
    apply isClosed_of_closure_subset
    intro p hp
    apply positive_of_nonnegative hd (j p) (frame_square hJ p (mem_extChartAt_target p)) (A p)
      (potentialForm_skew φ _ _ p (center_skew hw p))
      (potentialForm_type φ _ _ p (frame_square hJ p (mem_extChartAt_target p)) (center_type hw p))
      (atCenter χ p) (center_skew hχ p) (center_type hχ p) (center_positive hχ p) _
      (Real.exp_pos _) (he p)
    intro X
    by_cases hX : X = 0
    · simp [hX]
    have hlim : Tendsto (fun q ↦ Q p (chartAt E p q) X) (𝓝[S] p) (𝓝 (Q p (chartAt E p p) X)) :=
      ((hct p X).tendsto.comp ((ht p).tendsto.prodMk_nhds tendsto_const_nhds)).mono_left
        nhdsWithin_le_nhds
    have : NeBot (𝓝[S] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, (hlocal p).filter_mono nhdsWithin_le_nhds] with q hq h
    exact (h.mp hq X hX).le
  have hne : S.Nonempty := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hu.continuous.continuousOn
    refine ⟨p,fun X hX ↦ ?_⟩
    have hm : IsLocalMin (localPotential E φ p) (chartAt E p p) := by
      refine Eventually.of_forall fun x ↦ ?_
      change φ ((chartAt E p).symm (chartAt E p p)) ≤ φ ((chartAt E p).symm x)
      rw [(chartAt E p).left_inv (mem_chart_source E p)]
      exact hp (mem_univ _)
    dsimp [A,j]
    rw [potentialForm_apply]
    exact add_pos_of_pos_of_nonneg (center_positive hw p X hX)
      (complexHessian_nonneg (frame_square hJ p (mem_extChartAt_target p))
        (hc p) (frame_differentiable hJ p) hm X)
  have hall := IsClopen.eq_univ ⟨hcl,hop⟩ hne
  exact fun p ↦ (show p ∈ S from hall.symm ▸ mem_univ _)

end MAKH.CTW
