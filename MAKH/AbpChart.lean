module

public import MAKH.AbpScale
public import MAKH.AlmostDensity
public import MAKH.ViscMatrix

@[expose] public section

/-!
# Uniform contact geometry in a local almost Hermitian chart

A single radius and coordinate window suffice for all centers in a
neighborhood. The constants are fixed before either right hand side,
either solution, the contact point or the auxiliary parameter ε.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.Intrinsic MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem background_lower {J : E → E →L[ℝ] E} {bg : E → Tensor E} {s : Set E}
    (hs : IsCompact s) (hJ : ∀ z ∈ s, ContDiffAt ℝ 1 J z)
    (hω : ∀ z ∈ s, ContinuousAt bg z)
    (hp : ∀ z ∈ s, ∀ X, X ≠ 0 → 0 < bg z X (J z X)) :
    ∃ k : ℝ, 0 < k ∧ ∀ z ∈ s, ∀ X, k * ‖X‖^2 ≤ bg z X (J z X) := by
  have he (z X Y : E) : localForm J bg (fun _ ↦ 0) z X Y = bg z X Y := by
    rw [localForm_apply]
    have hu : Chart.dc J (fun _ ↦ 0) = 0 := by ext y u; simp [Chart.dc]
    simp [Chart.complexHessian, Chart.type11, Chart.ddc, hu]
  obtain ⟨k,_,hk,_,hb⟩ := localForm_bounds (u := fun _ ↦ 0) hs hJ hω
    (fun _ _ ↦ contDiffAt_const) (by simp_rw [he]; exact hp)
  exact ⟨k,hk,fun z hz X ↦ (hb z hz X).1.trans_eq (he _ _ _)⟩

theorem formOp_continuousOn {J : E → E →L[ℝ] E} {χ : E → Tensor E} {s : Set E}
    (hJ : ContinuousOn J s) (hχ : ContinuousOn χ s) :
    ContinuousOn (fun z ↦ (formOp (J z) (χ z)).det) s := by
  have hf : ContinuousOn (fun z ↦ (χ z).flip) s :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hχ
  have hu : ContinuousOn (fun z ↦ formOp (J z) (χ z)) s :=
    continuousOn_const.clm_comp (hf.clm_comp hJ)
  exact ContinuousLinearMap.continuous_det.comp_continuousOn hu

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- Compact subcharts have the required background bounds for any fixed radius. -/
theorem background_bounds (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (p : M) {s : Set E} (hs : IsCompact s)
    (hsub : s ⊆ (extChartAt 𝓘(ℝ,E) p).target) (R : ℝ) :
    ∃ k L D : ℝ, 0 < k ∧ 0 < D ∧ ∀ z ∈ s,
      ‖inFrame J p z‖ ≤ L ∧ ‖fderiv ℝ (inFrame J p) z‖ ≤ L ∧
      (∀ X, k * ‖X‖^2 ≤ inFrameForm ωg p z X (inFrame J p z X)) ∧
      (formOp (inFrame J p z) (R^2 • inFrameForm χ p z)).det ≤ D := by
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  obtain ⟨k,hk,hlo⟩ := background_lower (J := inFrame J p) (bg := inFrameForm ωg p) hs
    (fun _ hz ↦ (ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)).of_le (by simp))
    (fun _ hz ↦ (hw.1 p).continuousOn.continuousAt (ho.mem_nhds (hsub hz)))
    (fun _ hz ↦ inFrameForm_positive hw p (hsub hz))
  have hc := (hJ.1 p).continuousOn.mono hsub
  obtain ⟨L,hL⟩ := hs.bddAbove_image hc.norm
  obtain ⟨D,hD⟩ := hs.bddAbove_image
    (((hJ.1 p).fderiv_of_isOpen (m := 0) ho (by simp)).continuousOn.norm.mono hsub)
  obtain ⟨C,hC⟩ := hs.bddAbove_image (formOp_continuousOn hc
    ((continuousOn_const (c := R^2)).smul ((hχ.1 p).continuousOn.mono hsub)))
  refine ⟨k,max L D,max 1 C,hk,lt_max_of_lt_left zero_lt_one,fun z hz ↦ ?_⟩
  exact ⟨(hL ⟨z,hz,rfl⟩).trans (le_max_left _ _), (hD ⟨z,hz,rfl⟩).trans (le_max_right _ _),
    hlo z hz, (hC ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

/-- Coordinate vector of the moving center q is taken in the fixed chart p. -/
def chartRead (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E M]
    (p q : M) (R : ℝ) (φ : M → ℝ) : E → ℝ :=
  localPotential E φ p ∘ rescale (chartAt E p q) R

/-- The uniform conclusion of the local geometric computation.
In particular, d and the extremal pair do not enter the choice of chart.
The quantified upper bound on the perturbation makes shrinking it possible. -/
def ChartBound (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K a D : ℝ) (p q : M) (R : ℝ) : Prop :=
  q ∈ (chartAt E p).source ∧ 0 < R ∧
  closedBall (chartAt E p p) (2 * R) ⊆ (chartAt E p).target ∧
  chartAt E p q ∈ closedBall (chartAt E p p) R ∧
  ∀ (φ v F G : M → ℝ) (b c : ℝ), solution n hw hχ φ F b → solution n hw hχ v G c →
    (∀ y, |F y| ≤ K) → ∀ δ ε : ℝ, 0 < δ → δ ≤ a → 0 < ε → ε ≤ 1 →
      ∀ x ∈ contactSet (tilt (chartRead E p q R φ) (chartRead E p q R v) ε δ) (δ*ε),
        |(fderiv ℝ (gradient (tilt (chartRead E p q R φ) (chartRead E p q R v) ε δ)) x).det| ≤ D

omit [FiniteDimensional ℝ E] in
theorem rescale_mem {z y x : E} {R : ℝ} (hR : 0 < R) (hy : y ∈ closedBall z R)
    (hx : x ∈ closedBall 0 1) : rescale y R x ∈ closedBall z (2 * R) := by
  have hn : ‖x‖ ≤ 1 := by simpa using hx
  have h := dist_triangle (rescale y R x) y z
  rw [rescale, dist_self_add_left, norm_smul, Real.norm_of_nonneg hR.le] at h
  apply mem_closedBall.mpr
  unfold rescale
  linarith only [h, mem_closedBall.mp hy, mul_le_of_le_one_right hR.le hn]


variable [CompactSpace M] [Nonempty M]

theorem local_chart_bound (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) (p : M) :
    ∃ a D R : ℝ, 0 < a ∧ 0 < D ∧ ∀ᶠ q in 𝓝 p, ChartBound n hw hχ K a D p q R := by
  obtain ⟨C,_,hC⟩ := density_bounds hd hJ hw hχ K
  let f := chartAt E p
  have ht := f.map_source (mem_chart_source E p)
  obtain ⟨r,hr,hrsub⟩ := nhds_basis_closedBall.mem_iff.mp (f.open_target.mem_nhds ht)
  let R := min 1 (r/2)
  have hR : 0 < R := lt_min one_pos (half_pos hr)
  have hu : closedBall (f p) (2 * R) ⊆ f.target :=
    (closedBall_subset_closedBall (by linarith only [show R ≤ r/2 from min_le_right _ _])).trans hrsub
  have hsub : closedBall (f p) (2 * R) ⊆ (extChartAt 𝓘(ℝ,E) p).target := by
    simpa [mfld_simps] using hu
  obtain ⟨k,L,D,hk,hD,hb⟩ := background_bounds hJ hw hχ p (isCompact_closedBall _ _) hsub R
  let a := R^2 * k / (1 + 7/2 * L^2)
  have ha : 0 < a := by unfold a; positivity
  have hnear : ∀ᶠ q in 𝓝 p, f q ∈ closedBall (f p) R :=
    (f.continuousAt (mem_chart_source E p)) (closedBall_mem_nhds _ hR)
  refine ⟨a,D * Real.exp (K+C)^2,R,ha,by positivity,?_⟩
  filter_upwards [hnear, f.open_source.mem_nhds (mem_chart_source E p)] with q hq hqs
  refine ⟨hqs,hR,hu,hq,?_⟩
  intro φ v F G b c hφ hv hF δ ε hδ hδa hε hε' x hx
  let y := rescale (f q) R x
  have hy : y ∈ closedBall (f p) (2*R) := rescale_mem hR hq (ball_subset_closedBall hx.1)
  have hyt := hsub hy
  have ho : IsOpen (extChartAt 𝓘(ℝ,E) p).target := by
    simpa [mfld_simps] using f.open_target
  have hf : ContDiffAt ℝ 2 (localPotential E φ p) y :=
    f.open_target.contDiffOn_iff.mp (potential_smoothOn hφ.1 p (Subset.refl _)) (hu hy)
  have hv' : ContDiffAt ℝ 2 (localPotential E v p) y :=
    f.open_target.contDiffOn_iff.mp (potential_smoothOn hv.1 p (Subset.refl _)) (hu hy)
  have hj : DifferentiableAt ℝ (inFrame J p) y :=
    (ho.contDiffOn_iff.mp (hJ.1 p) hyt).differentiableAt (by simp)
  obtain ⟨hL,hL',hk',hD'⟩ := hb y hy
  have he := scaled_contact_det (z := f q) (R := R) (x := x)
    («ω» := inFrameForm ωg p) (χ := inFrameForm χ p)
    hd hR (min_le_left _ _) hf hv' hj (frame_square hJ p hyt) hL hL' hk'
    (form_skew hw p y) (form_type hw p hyt) (local_positive hJ hφ p hyt)
    (local_positive hJ hv p hyt) (form_skew hχ p y) (form_type hχ p hyt)
    (inFrameForm_positive hχ p hyt) (local_equation hJ hφ p hyt) hε hε' hδ
    ((le_div_iff₀ (by positivity : 0 < 1 + 7/2*L^2)).mp hδa) hx
  have hh := (hC φ F b hφ hF).1
  have hb' : b ≤ C := (le_abs_self b).trans hh
  have hfe := add_le_add ((le_abs_self _).trans (hF ((extChartAt 𝓘(ℝ,E) p).symm y))) hb'
  exact he.trans (mul_le_mul hD' (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hfe) 2) (sq_nonneg _) hD.le)

end MAKH.Abp
