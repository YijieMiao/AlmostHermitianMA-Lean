module
public import Paper.MeanSphere

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

variable {q : ℝ → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma radial_test_smooth (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ioo 0 R) :
    ContDiff ℝ 1 (fun x : E => q ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have h₀ : ‖x‖ ∉ tsupport q := fun h => by simpa [hx] using (hs h).1
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      ((isClosed_tsupport q).isOpen_compl.mem_nhds h₀)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact ((hq.of_le (by simp)).contDiffAt).comp x (contDiffAt_id.norm ℝ hx)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma radial_test_diff (hq : ContDiff ℝ ∞ q) {r : ℝ} (hr : 0 < r)
    (θ : sphere (0:E) 1) (w : E) :
    fderiv ℝ (fun x : E => q ‖x‖) (r • (θ:E)) w = deriv q r * ⟪(θ:E),w⟫_ℝ := by
  let x := r • (θ:E)
  have hn : ‖x‖ = r := by
    rw [show x = _ from rfl,norm_smul,norm_eq_of_mem_sphere θ,mul_one,Real.norm_of_nonneg hr.le]
  have h : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    differentiableAt_id.norm ℝ (norm_pos_iff.mp (hn.symm ▸ hr : 0 < ‖x‖))
  have he := congrArg (fun t : E →L[ℝ] ℝ => t w) ((h.hasFDerivAt.pow 2).fderiv.symm.trans
    (fderiv_norm_sq_apply x))
  have hs : fderiv ℝ (fun y : E => ‖y‖) x w = ⟪(θ:E),w⟫_ℝ := by
    simp [hn,x] at he
    apply mul_left_cancel₀ hr.ne'
    linarith
  change fderiv ℝ (q ∘ fun y : E => ‖y‖) x w = _
  rw [fderiv_comp x (hq.differentiable (by simp) _) h, ContinuousLinearMap.comp_apply,
      hn,hs,mul_comm]
  simpa only [smul_eq_mul,mul_one,fderiv_apply_one_eq_deriv] using (fderiv ℝ q r).map_smul ⟪(θ:E),w⟫_ℝ (1:ℝ)

omit [Nontrivial E] in
lemma laplacian_test (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {K : E → ℝ} (hK : ContDiff ℝ 1 K) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ∫ x, Δ f x * K x ∂μ = -∫ x, ∑ i, fderiv ℝ K x (b i) * fderiv ℝ f x (b i) ∂μ := by
  refine hK.continuous.locallyIntegrable.integral_laplacian_mul_eq_neg_integral_sum
    (hK.continuous_fderiv one_ne_zero).locallyIntegrable ?_ hf hc b
  intro g hg hgc v
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _ _ _
    (fun x _ => hK.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  · exact (((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact (hK.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hgc.fderiv ℝ).comp_left
      (g:=fun L : E →L[ℝ] ℝ => L v) rfl).mul_left
  · exact (hK.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left

def source (μ : Measure E) (f : E → ℝ) (r : ℝ) :=
  r ^ (Module.finrank ℝ E - 1) * sphereIntegral μ (Δ f) r

def boundary (μ : Measure E) (f : E → ℝ) (r : ℝ) :=
  r ^ (Module.finrank ℝ E - 1) * normalIntegral μ f r

lemma radial_parts (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ioo 0 R) :
    ∫ r in Ioi 0, q r * source μ f r = -∫ r in Ioi 0, deriv q r * boundary μ f r := by
  let b := stdOrthonormalBasis ℝ E
  let K (x : E) := q ‖x‖
  have hK : ContDiff ℝ 1 K := radial_test_smooth hq hs
  have h₁ : Integrable (fun x => Δ f x * K x) μ :=
    (hf.continuous_laplacian.mul hK.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (TauCeti.tsupport_laplacian_subset _ h)).mul_right
  have h₂ : Integrable (fun x => ∑ i, fderiv ℝ K x (b i) * fderiv ℝ f x (b i)) μ := by
    apply integrable_finsetSum
    intro i _
    exact (((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hf.continuous_fderiv (by decide)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (g:=fun L : E →L[ℝ] ℝ => L (b i)) rfl).mul_left
  have eq := laplacian_test (μ:=μ) hf hc hK b
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ h₁,
      TauCeti.integral_eq_integral_Ioi_integral_toSphere _ h₂] at eq
  refine Eq.trans ?_ (eq.trans (congrArg Neg.neg ?_))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hk (θ : sphere (0:E) 1) : K (r • (θ:E)) = q r := by
      unfold K; rw [norm_smul,norm_eq_of_mem_sphere θ,mul_one,Real.norm_of_nonneg (le_of_lt hr)]
    simp_rw [hk]
    rw [integral_mul_const,smul_eq_mul,source,sphereIntegral]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have he (θ : sphere (0:E) 1) :
        ∑ i, fderiv ℝ K (r • (θ:E)) (b i) * fderiv ℝ f (r • (θ:E)) (b i) =
          deriv q r * fderiv ℝ f (r • (θ:E)) (θ:E) := by
      have hl := congrArg (fderiv ℝ f (r • (θ:E))) (b.sum_repr (θ:E))
      simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,smul_eq_mul] at hl
      simp_rw [K,radial_test_diff hq hr,mul_assoc,← Finset.mul_sum]
      simpa [real_inner_comm] using congrArg (deriv q r * ·) hl
    simp_rw [he]
    rw [integral_const_mul,smul_eq_mul,boundary,normalIntegral]
    ring

/-- The flux of the gradient through the sphere equals the integral
of the Laplacian on the ball. -/
theorem flux_ball (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hR : 0 < R) :
    boundary μ f R = ∫ x in ball (0:E) R, Δ f x ∂μ := by
  let G (r : ℝ) := ∫ s in (0:ℝ)..r, source μ f s
  have h₁ : Continuous (source μ f) :=
    (continuous_pow _).mul (sphere_continuous hf.continuous_laplacian)
  have h₂ : Continuous (boundary μ f) := (continuous_pow _).mul (normal_continuous hf)
  have hd (r) : HasDerivAt G (source μ f r) r :=
    intervalIntegral.integral_hasDerivAt_right (h₁.intervalIntegrable _ _)
      h₁.aestronglyMeasurable.stronglyMeasurableAtFilter h₁.continuousAt
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have test (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ Ioo 0 R) :
      ∫ s, deriv q s • (G s - boundary μ f s) = 0 := by
    have hs' : tsupport (deriv q) ⊆ Ioo 0 R := tsupport_deriv_subset.trans hs
    have reduce {a b : ℝ → ℝ} (ha : tsupport a ⊆ Ioo 0 R) :
        (∫ s in Ioi 0, a s * b s) = ∫ s in (0:ℝ)..R, a s * b s := by
      rw [intervalIntegral.integral_of_le hR.le,integral_Ioc_eq_integral_Ioo]
      have hh (s) (hh : s ∉ Ioo 0 R) : a s * b s = 0 := by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hh (ha h)),zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi 0)
            (fun s h => hh s (fun h' => h h'.1)),
          setIntegral_eq_integral_of_forall_compl_eq_zero hh]
    have hv := radial_parts (μ:=μ) hf hc hq hs
    have hq₁ := hq.continuous_deriv (by simp)
    rw [reduce hs, reduce hs'] at hv
    have hw := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hq.continuous.continuousOn hG.continuousOn
      (fun s _ => (hq.differentiable (by simp) s).hasDerivAt)
      (fun s _ => hd s) (hq₁.intervalIntegrable 0 R) (h₁.intervalIntegrable _ _)
    rw [show q R = 0 from image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl R (hs h).2),
        show q 0 = 0 from image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 0 (hs h).1),
        zero_mul,zero_mul,sub_zero,zero_sub,hv,neg_inj] at hw
    have hzero (s) (h : s ∉ Ioo 0 R) : deriv q s • (G s - boundary μ f s) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => h (hs' h')),zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
        ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le]
    simp_rw [smul_eq_mul,mul_sub]
    erw [intervalIntegral.integral_sub ((hq₁.mul hG).intervalIntegrable _ _)
        ((hq₁.mul h₂).intervalIntegrable _ _),hw,sub_self]
  obtain ⟨c,he⟩ := (hG.sub h₂).continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero test
  have he' := he.closure (hG.sub h₂) continuous_const
  rw [closure_Ioo hR.ne] at he'
  have h₀ : G 0 - boundary μ f 0 = c := he' (left_mem_Icc.mpr hR.le)
  simp [G,boundary,normal_zero] at h₀
  have h : G R - boundary μ f R = c := he' (right_mem_Icc.mpr hR.le)
  rw [← h₀,sub_eq_zero] at h
  rw [← h,TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    ((hf.continuous_laplacian.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)]
  unfold G
  rw [intervalIntegral.integral_of_le hR.le,integral_Ioc_eq_integral_Ioo]
  rfl

end MAKH.BT.Radial
