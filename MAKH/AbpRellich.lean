module

public import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Local L¹ compactness by the translation criterion

The compactness result applies to C¹ functions with a common bound on
the L¹ norms of the function and first derivative on compact subcharts.
The cutoff is chosen once, independently of the sequence.
-/

noncomputable section

namespace MAKH.Abp

open Filter Topology MeasureTheory Set Metric
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem eLp_one_le {V : Type*} [NormedAddCommGroup V] {u : E → V}
    (hu : MemLp u 1 μ) {C : ℝ} (hC : (∫ x, ‖u x‖ ∂μ) ≤ C) :
    eLpNorm u 1 μ ≤ ENNReal.ofReal C := by
  rw [hu.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simpa using ENNReal.ofReal_mono hC

/-- The translation criterion with explicit L¹ derivative bounds. -/
theorem rellich_compact_support {s : Set E} (hs : IsCompact s)
    (u : ℕ → E → ℝ) (hu : ∀ i, ContDiff ℝ 1 (u i))
    (hsupp : ∀ i, tsupport (u i) ⊆ s)
    {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, (∫ x, ‖u i x‖ ∂μ) ≤ B)
    (hc : ∀ i, (∫ x, ‖fderiv ℝ (u i) x‖ ∂μ) ≤ C) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x, |u (τ i) x - u (τ j) x| ∂μ) < ε := by
  have hs' (i) : HasCompactSupport (u i) := hs.of_isClosed_subset
    (isClosed_tsupport _) (hsupp i)
  have hi (i) : MemLp (u i) 1 μ := (hu i).continuous.memLp_of_hasCompactSupport (hs' i)
  let v := fun i ↦ (hi i).toLp (u i)
  have hv (i) : ⇑(v i) =ᵐ[μ] u i := (hi i).coeFn_toLp
  have hcompact : IsCompact (closure (range v)) := by
    apply TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
      (M := ENNReal.ofReal B) ENNReal.one_ne_top hs.isBounded _ ENNReal.ofReal_ne_top
    · rintro _ ⟨i,rfl⟩
      rw [eLpNorm_congr_ae (hv i)]
      exact eLp_one_le μ (hi i) (hb i)
    · intro ε hε
      by_cases htop : ε = ⊤
      · exact ⟨1,one_pos,fun _ _ _ _ ↦ htop ▸ le_top⟩
      let δ := ε.toReal / (C+1)
      have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' htop) (by positivity)
      refine ⟨δ,hδ,?_⟩
      rintro _ ⟨i,rfl⟩ h hh
      have he : (fun x ↦ v i (x+h) - v i x) =ᵐ[μ] fun x ↦ u i (x+h) - u i x := by
        have ht := (hv i).comp_tendsto
          (measurePreserving_add_right μ h).quasiMeasurePreserving.tendsto_ae
        filter_upwards [hv i, ht] with x hx hy
        rw [hx]
        exact congrArg (· - u i x) hy
      rw [eLpNorm_congr_ae he]
      have hm : MemLp (fderiv ℝ (u i)) 1 μ :=
        ((hu i).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport ((hs' i).fderiv ℝ)
      refine ((hu i).eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv le_rfl h).trans
        ((mul_le_mul_right (eLp_one_le μ hm (hc i)) ‖h‖ₑ).trans ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h), ← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_mono ((mul_le_mul hh.le (by linarith : C ≤ C + 1) hC hδ.le).trans_eq
        (div_mul_cancel₀ _ (by positivity : C+1 ≠ 0)))
    · rintro _ ⟨i,rfl⟩
      filter_upwards [hv i] with x hx
      intro h
      exact hx.trans (image_eq_zero_of_notMem_tsupport (fun hx' ↦ h (hsupp i hx')))
  obtain ⟨_,_,τ,hτ,ht⟩ := hcompact.tendsto_subseq (x := v)
    (fun i ↦ subset_closure (mem_range_self i))
  refine ⟨τ,hτ,fun ε hε ↦ ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  refine ⟨N,fun i hi' j hj ↦ ?_⟩
  have hd := hN i hi' j hj
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at hd
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hd
  filter_upwards [Lp.coeFn_sub (v (τ i)) (v (τ j)), hv (τ i), hv (τ j)] with x h hx hy
  simp only [Function.comp_apply, h, Pi.sub_apply, hx, hy, Real.norm_eq_abs]


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cutoff_contDiff {z : E} (η : ContDiffBump z) {u : E → ℝ}
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 u x) :
    ContDiff ℝ 1 (fun x ↦ η x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closedBall z η.rOut
  · exact η.contDiff.contDiffAt.mul (hu x hx)
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    have h := η.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hy)).le
    simp [h]

private theorem integral_cutoff {z : E} (η : ContDiffBump z) {u : E → ℝ}
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 u x)
    {K B C : ℝ} (hK : 0 ≤ K) (hk : ∀ x, |u x| ≤ K)
    (hb : ∀ x ∈ closedBall z η.rOut, ‖fderiv ℝ (⇑η) x‖ ≤ B)
    (hc : (∫ x in closedBall z η.rOut, ‖fderiv ℝ u x‖ ∂μ) ≤ C) :
    (∫ x, ‖η x * u x‖ ∂μ) ≤ K * μ.real (closedBall z η.rOut) ∧
      (∫ x, ‖fderiv ℝ (fun y ↦ η y * u y) x‖ ∂μ) ≤ C + K*B * μ.real (closedBall z η.rOut) := by
  let s := closedBall z η.rOut
  let v := fun x ↦ η x * u x
  have hs := isCompact_closedBall z η.rOut
  have hv := cutoff_contDiff η hu
  have hf : tsupport v ⊆ s := tsupport_mul_subset_left.trans η.tsupport_eq.subset
  have hη (x : E) : ‖η x‖ ≤ 1 := by rw [Real.norm_of_nonneg η.nonneg]; exact η.le_one
  have hi : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) s μ := by
    have h : ContinuousOn (fun x ↦ ‖fderiv ℝ u x‖) s := fun x hx ↦
      ((hu x hx).fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
    exact h.integrableOn_compact hs
  constructor
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun x hx ↦ by
        rw [show η x * u x = 0 from image_eq_zero_of_notMem_tsupport (f := v) (fun h ↦ hx (hf h)),
          norm_zero])]
    have ha := setIntegral_mono_on (hv.continuous.norm.continuousOn.integrableOn_compact hs
      (μ := μ)) (integrableOn_const (C := K) hs.measure_lt_top.ne)
      isClosed_closedBall.measurableSet (fun x _ ↦ by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hη x)).trans
          (by simpa only [Real.norm_eq_abs] using hk x))
    simpa only [setIntegral_const, smul_eq_mul, mul_comm K] using ha
  · have hd : tsupport (fderiv ℝ v) ⊆ s := (tsupport_fderiv_subset ℝ).trans hf
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun x hx ↦ by
        rw [show fderiv ℝ v x = 0 from image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hd h)),
          norm_zero])]
    have hi' : IntegrableOn (fun _ ↦ K*B) s μ := integrableOn_const hs.measure_lt_top.ne
    refine le_trans (setIntegral_mono_on
      ((hv.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact hs)
      (hi.add hi') isClosed_closedBall.measurableSet ?_) ?_
    · intro x hx
      have hη' : DifferentiableAt ℝ (⇑η) x := (η.contDiff (n := 1)).differentiable one_ne_zero x
      change ‖fderiv ℝ (⇑η * u) x‖ ≤ ‖fderiv ℝ u x‖ + K*B
      rw [(hη'.hasFDerivAt.mul (hu x hx).differentiableAt_one.hasFDerivAt).fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη x)
      · rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hk x) (hb x hx) (norm_nonneg _) hK
    · simp only [Pi.add_apply]
      rw [integral_add hi hi', setIntegral_const, smul_eq_mul, mul_comm (K*B)]
      exact (add_le_add hc le_rfl)



/-- Compactness on an arbitrary closed ball strictly inside the chart.
Only a single larger compact subball is used to localize the energy. -/
theorem rellich_on_chart {z : E} {r : ℝ} (hr : 0 < r)
    {U : Set E} (ho : IsOpen U) (hsub : closedBall z r ⊆ U)
    (u : ℕ → E → ℝ) (hu : ∀ i, ∀ x ∈ U, ContDiffAt ℝ 1 (u i) x)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ i x, |u i x| ≤ K)
    (hd : ∀ R : ℝ, r < R → closedBall z R ⊆ U → ∃ C : ℝ,
      ∀ i, (∫ x in closedBall z R, ‖fderiv ℝ (u i) x‖ ∂μ) ≤ C) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x in closedBall z r, |u (τ i) x - u (τ j) x| ∂μ) < ε := by
  obtain ⟨δ,hδ,hb⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open ho hsub
  rw [cthickening_closedBall hδ.le hr.le] at hb
  let η : ContDiffBump z := ⟨r,δ+r,hr,by linarith⟩
  let s := closedBall z (δ+r)
  have hη : ContDiff ℝ 1 η := η.contDiff
  obtain ⟨B,hB⟩ := (isCompact_closedBall z (δ+r)).exists_bound_of_continuousOn
    (hη.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C,hC⟩ := hd (δ+r) (by linarith) hb
  let v := fun i x ↦ η x * u i x
  have hu' (i) : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 (u i) x :=
    fun x hx ↦ hu i x (hb hx)
  have hv (i) : ContDiff ℝ 1 (v i) := cutoff_contDiff η (hu' i)
  have hvs (i) : tsupport (v i) ⊆ s := tsupport_mul_subset_left.trans η.tsupport_eq.subset
  have hi (i) := integral_cutoff μ η (hu' i) hK (hk i) hB (hC i)
  obtain ⟨τ,hτ,ht⟩ := rellich_compact_support μ (isCompact_closedBall z (δ+r)) v hv hvs
    (C := max 0 (C+K*B*μ.real s)) (le_max_left _ _) (fun i ↦ (hi i).1)
    (fun i ↦ (hi i).2.trans (le_max_right _ _))
  refine ⟨τ,hτ,fun ε hε ↦ ?_⟩
  obtain ⟨N,hN⟩ := ht ε hε
  refine ⟨N,fun i hi' j hj ↦ ?_⟩
  have he : ∀ᵐ x ∂μ.restrict (closedBall z r),
      |u (τ i) x - u (τ j) x| = |v (τ i) x - v (τ j) x| := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    simp only [v,η.one_of_mem_closedBall hx,one_mul]
  rw [integral_congr_ae he]
  have hm (i) : Integrable (v i) μ := (hv i).continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hvs i))
  exact (integral_mono_measure (Measure.restrict_le_self (s := closedBall z r) (μ := μ))
    (ae_of_all _ fun x ↦ abs_nonneg _) ((hm _).sub (hm _)).abs).trans_lt (hN i hi' j hj)

end MAKH.Abp
