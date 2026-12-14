module

public import MAKH.AbpIntegral
public import MAKH.AlmostChange

@[expose] public section

/-! Uniform comparison of oscillation centers on overlapping coordinate balls,
with respect to the actual pushforwards of Haar measure. -/

noncomputable section
namespace MAKH.Abp

open MAKH.AH Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M] [BorelSpace M]

def patchOpen (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M] (P : M × ℝ) : Set M :=
  (chartAt E P.1).source ∩ (chartAt E P.1) ⁻¹' ball (chartAt E P.1 P.1) (2 * P.2)

private theorem patch_subset_integral {P : M × ℝ} (hp : validPatch E P)
    (g : M → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {s : Set E} (hs : s ⊆ closedBall (chartAt E P.1 P.1) (2 * P.2)) :
    (∫ z in s, g ((chartAt E P.1).symm z) ∂μ) ≤ ∫ x, g x ∂patchMeasure μ P := by
  have hd := (chartAt E P.1).continuousOn_symm.mono hp.2
  rw [patchMeasure, integral_map (hd.aemeasurable isClosed_closedBall.measurableSet)
    hg.aestronglyMeasurable]
  exact setIntegral_mono_set ((hg.comp_continuousOn hd).integrableOn_compact
    (isCompact_closedBall _ _)) (ae_of_all _ (fun _ ↦ hn _)) (ae_of_all _ (fun _ h ↦ hs h))

variable [IsManifold 𝓘(ℝ,E) ∞ M]

set_option maxHeartbeats 900000 in
theorem patch_overlap_integrals {P Q : M × ℝ} (hp : validPatch E P) (hq : validPatch E Q)
    {x : M} (hx : x ∈ patchOpen E P) (hy : x ∈ patchOpen E Q) :
    ∃ (s : Set E) (δ : ℝ), IsCompact s ∧ s ⊆ (chartAt E P.1).target ∧
      0 < μ.real s ∧ 0 < δ ∧ ∀ g : M → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
        (∫ z in s, g ((chartAt E P.1).symm z) ∂μ) ≤ (∫ x, g x ∂patchMeasure μ P) ∧
        δ * (∫ z in s, g ((chartAt E P.1).symm z) ∂μ) ≤ ∫ x, g x ∂patchMeasure μ Q := by
  let e := chartAt E P.1
  let d := chartAt E Q.1
  let z := e x
  let F := changeChart E P.1 Q.1
  have hz : z ∈ (extChartAt 𝓘(ℝ,E) P.1).target := by
    simpa [mfld_simps] using e.map_source hx.1
  have hz' : (extChartAt 𝓘(ℝ,E) P.1).symm z ∈ d.source := by
    change e.symm (e x) ∈ d.source
    rw [e.left_inv hx.1]
    exact hy.1
  have hFz : F z ∈ ball (d Q.1) (2 * Q.2) := by
    change d (e.symm (e x)) ∈ _
    rw [e.left_inv hx.1]
    exact hy.2
  have hU : ∀ᶠ t in 𝓝 z, t ∈ ball (e P.1) (2 * P.2) ∧
      e.symm t ∈ d.source ∧ F t ∈ ball (d Q.1) (2 * Q.2) := by
    filter_upwards [change_near P.1 Q.1 hz hz',isOpen_ball.mem_nhds
      (show z ∈ ball (e P.1) (2 * P.2) from hx.2),
      (change_smooth P.1 Q.1 hz hz').continuousAt (isOpen_ball.mem_nhds hFz)]
      with t ht ht' hF
    exact ⟨ht',ht.2,hF⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let s := closedBall z r
  have hsc : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ closedBall (e P.1) (2 * P.2) := fun _ ht ↦ ball_subset_closedBall (hs ht).1
  have he : s ⊆ e.target := hsub.trans hp.2
  have he' (t) (ht : t ∈ s) : t ∈ (extChartAt 𝓘(ℝ,E) P.1).target := by
    simpa [mfld_simps] using he ht
  have hd (t) (ht : t ∈ s) : e.symm t ∈ d.source := (hs ht).2.1
  have hsub' : F '' s ⊆ closedBall (d Q.1) (2 * Q.2) := by
    rintro _ ⟨t,ht,rfl⟩
    exact ball_subset_closedBall (hs ht).2.2
  have hinj : InjOn F s := by
    intro t ht u hu h
    exact e.symm.injOn (he ht) (he hu) (d.injOn (hd t ht) (hd u hu) h)
  have hsm (t) (ht : t ∈ s) : ContDiffAt ℝ ∞ F t :=
    change_smooth P.1 Q.1 (he' t ht) (hd t ht)
  let D := fun t ↦ |(fderiv ℝ F t).det|
  have hDc : ContinuousOn D s := by
    intro t ht
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hsm t ht).continuousAt_fderiv (by simp))).abs.continuousWithinAt
  obtain ⟨a,ha,hmin⟩ := hsc.exists_isMinOn ⟨z,mem_closedBall_self hr.le⟩ hDc
  have hpos : 0 < D a := by
    apply abs_pos.mpr
    exact (LinearMap.isUnit_det (fderiv ℝ F a).toLinearMap
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr
       (change_injective P.1 Q.1 (he' a ha) (hd a ha))))).ne_zero
  refine ⟨s,D a,hsc,he,ENNReal.toReal_pos (measure_closedBall_pos μ z hr).ne'
    hsc.measure_lt_top.ne,hpos,?_⟩
  intro g hg hn
  refine ⟨patch_subset_integral μ hp g hg hn hsub,?_⟩
  apply le_trans _ (patch_subset_integral μ hq g hg hn hsub')
  have hc : ContinuousOn (fun y ↦ g (e.symm y)) s :=
    hg.comp_continuousOn (e.continuousOn_symm.mono he)
  have hc' : ContinuousOn (fun y ↦ g (d.symm (F y))) s :=
    (hg.comp_continuousOn (d.continuousOn_symm.mono hq.2)).comp
      (fun t ht ↦ (hsm t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hsub' ⟨t,ht,rfl⟩)
  rw [← integral_const_mul, integral_image_eq_integral_abs_det_fderiv_smul μ
    (f' := fderiv ℝ F) hsc.isClosed.measurableSet
    (fun t ht ↦ ((hsm t ht).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj]
  simp only [smul_eq_mul]
  refine setIntegral_mono_on ((continuousOn_const.mul hc).integrableOn_compact hsc)
    ((hDc.mul hc').integrableOn_compact hsc) hsc.isClosed.measurableSet ?_
  intro t ht
  change D a * g (e.symm t) ≤ D t * g (d.symm (d (e.symm t)))
  rw [d.left_inv (hd t ht)]
  exact mul_le_mul_of_nonneg_right (hmin ht) (hn _)

theorem patch_centers_distance {P Q : M × ℝ} (hp : validPatch E P) (hq : validPatch E Q)
    {x : M} (hx : x ∈ patchOpen E P) (hy : x ∈ patchOpen E Q) (A B : ℝ) :
    ∃ L : ℝ, ∀ (f : M → ℝ), Continuous f → ∀ a b : ℝ,
      (∫ y, |f y - a| ∂patchMeasure μ P) ≤ A →
      (∫ y, |f y - b| ∂patchMeasure μ Q) ≤ B → |a-b| ≤ L := by
  obtain ⟨s,δ,hsc,he,hm,hδ,hi⟩ := patch_overlap_integrals μ hp hq hx hy
  refine ⟨(A+B/δ)/μ.real s,?_⟩
  intro f hf a b hfa hfb
  let e := chartAt E P.1
  have ha := (hi (fun y ↦ |f y-a|) (hf.sub continuous_const).abs
    (fun _ ↦ abs_nonneg _)).1.trans hfa
  have hb := (hi (fun y ↦ |f y-b|) (hf.sub continuous_const).abs
    (fun _ ↦ abs_nonneg _)).2.trans hfb
  have hc (c : ℝ) : IntegrableOn (fun t ↦ |f (e.symm t)-c|) s μ :=
    ((hf.sub continuous_const).abs.comp_continuousOn
      (e.continuousOn_symm.mono he)).integrableOn_compact hsc
  rw [le_div_iff₀ hm,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply le_trans _ (add_le_add ha ((le_div_iff₀ hδ).mpr ((mul_comm _ _).le.trans hb)))
  rw [← integral_add (hc a) (hc b)]
  refine setIntegral_mono_on (integrableOn_const hsc.measure_lt_top.ne)
    ((hc a).add (hc b)) hsc.isClosed.measurableSet ?_
  intro t _
  simpa only [abs_sub_comm a (f (e.symm t))] using abs_sub_le a (f (e.symm t)) b

end MAKH.Abp
