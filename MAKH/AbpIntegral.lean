module

public import MAKH.AbpChart

@[expose] public section

/-!
# Comparing the moving-ball integral to fixed coordinate integrals

We use the real change-of-variables theorem on the affine map to the
chart. Every integration region in the resulting measure is a fixed
compact subset of a chart, independent of the solution and of ε.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def validPatch (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M] (P : M × ℝ) : Prop :=
  0 < P.2 ∧ closedBall (chartAt E P.1 P.1) (2 * P.2) ⊆ (chartAt E P.1).target

variable {p q : M} {R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chartRead_smooth {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u)
    (hp : validPatch E (p,R)) (hq : chartAt E p q ∈ closedBall (chartAt E p p) R) :
    ContDiffOn ℝ 2 (chartRead E p q R u) (closedBall 0 1) :=
  (potential_smoothOn hu p hp.2).comp (rescale_smooth _ _).contDiffOn
    (fun _ hx ↦ rescale_mem hp.1 hq hx)

section Estimate

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ v F G : M → ℝ} {b c d a K D K₀ : ℝ}

/-- The local relative estimate with the Jacobian hypothesis discharged
by a chart bound and the two actual equations. -/
theorem relative_chart_contact (hchart : ChartBound n hw hχ K a D p q R)
    (hφ : solution n hw hχ φ F b) (hv : solution n hw hχ v G c)
    (hF : ∀ y, |F y| ≤ K) (ha : 0 < a) (hD : 0 ≤ D)
    (hK : 0 ≤ K₀) (hvlo : ∀ y, -K₀ ≤ v y) (hd : 0 < d) (hd' : d ≤ K₀)
    (hmin : ∀ y, φ q - (1-d/(2*(K₀+a+1))) * v q ≤ φ y - (1-d/(2*(K₀+a+1))) * v y)
    (hq : φ q - (1-d/(2*(K₀+a+1))) * v q ≤ -d) :
    (a / (4 * (K₀+a+1))) ^ finrank ℝ E * μ.real (ball (0:E) 1) * d ^ (finrank ℝ E + 1) ≤
      2 * D * ∫ x in ball 0 1, |chartRead E p q R φ x - chartRead E p q R v x| ∂μ := by
  obtain ⟨hs,hR,ht,hy,hjac⟩ := hchart
  have hp : validPatch E (p,R) := ⟨hR,ht⟩
  have hu := chartRead_smooth hφ.1 hp hy
  have hw' := chartRead_smooth hv.1 hp hy
  let ε := d/(2*(K₀+a+1))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity : 0 < 2*(K₀+a+1))).mpr (by linarith)
  have hi : IntegrableOn (fun x ↦ chartRead E p q R φ x - chartRead E p q R v x)
      (ball 0 1) μ :=
    ((hu.sub hw').continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hc := hu.sub ((contDiffOn_const (c := 1-ε)).mul hw')
  refine relative_contact μ hd ha hK hD (fun _ _ ↦ hvlo _) hi hc.continuousOn
    (hc.mono ball_subset_closedBall) ?_ ?_ (hjac φ v F G b c hφ hv hF a ε ha le_rfl hε hε')
  · apply isMinOn_iff.mpr
    intro y _
    simpa only [chartRead, localPotential, Function.comp_apply, rescale, smul_zero, add_zero,
      (chartAt E p).left_inv hs] using hmin ((chartAt E p).symm (rescale (chartAt E p q) R y))
  · simpa only [chartRead, localPotential, Function.comp_apply, rescale, smul_zero, add_zero,
      (chartAt E p).left_inv hs] using hq

end Estimate

variable [MeasurableSpace M] [BorelSpace M]

/-- A single unweighted chart measure pushed to M. -/
def patchMeasure (P : M × ℝ) : Measure M :=
  Measure.map (chartAt E P.1).symm (μ.restrict (closedBall (chartAt E P.1 P.1) (2 * P.2)))

/-- A concrete finite sum. The list records the chart centers and radii. -/
def atlasMeasure (W : List (M × ℝ)) : Measure M := (W.map (patchMeasure μ)).sum

omit [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [BorelSpace E] in
theorem atlasMeasure_finite (W : List (M × ℝ)) : IsFiniteMeasure (atlasMeasure μ W) := by
  induction W with
  | nil => simp only [atlasMeasure, List.map_nil, List.sum_nil]; infer_instance
  | cons P W ih =>
    have hμ : IsFiniteMeasure (μ.restrict (closedBall (chartAt E P.1 P.1) (2*P.2))) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    change IsFiniteMeasure (patchMeasure μ P + atlasMeasure μ W)
    unfold patchMeasure
    infer_instance

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [BorelSpace M] [InnerProductSpace ℝ E] in
theorem atlasMeasure_append (W V : List (M × ℝ)) :
    atlasMeasure μ (W ++ V) = atlasMeasure μ W + atlasMeasure μ V := by
  simp only [atlasMeasure, List.map_append, List.sum_append]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem patch_integral (hp : validPatch E (p,R))
    (hq : chartAt E p q ∈ closedBall (chartAt E p p) R)
    {g : M → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    R ^ finrank ℝ E * (∫ x in ball 0 1, chartRead E p q R g x ∂μ) ≤
      ∫ y, g y ∂patchMeasure μ (p,R) := by
  let f := rescale (chartAt E p q) R
  let t := closedBall (chartAt E p p) (2 * R)
  have hi : InjOn f (ball 0 1) := by
    intro x _ y _ h
    exact smul_right_injective E hp.1.ne' (add_left_cancel h)
  have hsub : f '' ball 0 1 ⊆ t := by
    rintro _ ⟨x,hx,rfl⟩
    exact rescale_mem hp.1 hq (ball_subset_closedBall hx)
  have hh : ContinuousOn (chartAt E p).symm t := (chartAt E p).continuousOn_symm.mono hp.2
  have hc : ContinuousOn (g ∘ (chartAt E p).symm) t := hg.comp_continuousOn hh
  have h₂ := setIntegral_mono_set (hc.integrableOn_compact (isCompact_closedBall _ _) (μ := μ))
    (ae_of_all _ fun y ↦ hn _) (ae_of_all _ fun _ ↦ hsub (a := _))
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ
    (s := ball (0:E) 1) (f := f) (f' := fun _ ↦ R • ContinuousLinearMap.id ℝ E)
    isOpen_ball.measurableSet (fun y _ ↦ (rescale_deriv _ _ y).hasFDerivWithinAt) hi
    (g ∘ (chartAt E p).symm)
  have hd : (R • ContinuousLinearMap.id ℝ E).det = R ^ finrank ℝ E := by
    change LinearMap.det (R • (LinearMap.id : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  simp only [hd, abs_of_nonneg (pow_nonneg hp.1.le _), smul_eq_mul,
    integral_const_mul] at he
  rw [patchMeasure, integral_map (hh.aemeasurable isClosed_closedBall.measurableSet)
    hg.aestronglyMeasurable]
  exact he.symm.le.trans h₂

end MAKH.Abp
