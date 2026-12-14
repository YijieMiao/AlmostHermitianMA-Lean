module

public import MAKH.AbpFlux

@[expose] public section

/-!
# The local derivative integral from positivity and the C⁰ bound

Integrating the compactly supported flux avoids boundary terms and
allows the compactness argument to use ordinary Lebesgue measure.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  {J : E → E →L[ℝ] E} {z : E} (η : ContDiffBump z) {u : E → ℝ} (K : ℝ)

/-- Integral of a coordinate derivative of a compactly supported C¹ function. -/
theorem integral_directional_zero {s : Set E} (hs : IsCompact s) {g : E → ℝ}
    (hg : ContDiff ℝ 1 g) (ht : tsupport g ⊆ s) (v : E) :
    ∫ x in s, fderiv ℝ g x v ∂μ = 0 := by
  have hgc : HasCompactSupport g := hs.of_isClosed_subset (isClosed_tsupport _) ht
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := μ) hgc
  have hz (x) (hx : x ∉ s) : fderiv ℝ g x v = 0 := by
    have he : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h ↦ hx (ht (tsupport_fderiv_subset ℝ h)))
    rw [he,zero_apply]
  have hc : Continuous (fun x ↦ fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have htc : HasCompactSupport (fun x ↦ fderiv ℝ g x v) :=
    HasCompactSupport.intro hs hz
  have hid := hc.integrable_of_hasCompactSupport (μ := μ) htc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E ↦ (1:ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hid) (by simpa using hi)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg.differentiable one_ne_zero x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simpa using h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem flux_smooth (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x) (k : ι) :
    ContDiff ℝ 1 (flux e J η u K k) := by
  unfold flux
  refine cutoff_contDiff η fun x hx ↦ ?_
  exact η.contDiff.contDiffAt.mul (((hu x hx).of_le (by simp) |>.add contDiffAt_const).mul
    (((hu x hx).fderiv_right (m := 1) le_rfl).clm_apply (column_smooth e J x (hJ x hx) k)))

theorem cutoff_energy (ω : E → Tensor E)
    (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ closedBall z η.rOut, ∀ X, J x (J x X) = -X)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, |u x| ≤ K)
    (hp : ∀ x ∈ closedBall z η.rOut, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : ∀ x ∈ closedBall z η.rOut, bgTrace e J ω x ≤ T)
    (he : ∀ x ∈ closedBall z η.rOut, ‖errorField e J η x‖ ≤ T) :
    (∫ x in closedBall z η.rIn, ‖fderiv ℝ u x‖ ∂μ) ≤
      μ.real (closedBall z η.rOut) * (2*K*T + (2*K*T+1)^2) := by
  let s := closedBall z η.rOut
  let g := fun k x ↦ fderiv ℝ (flux e J η u K k) x (e k)
  have hs := isCompact_closedBall z η.rOut
  have hc (k) := flux_smooth e η K hJ hu k
  have hi (k) (_ : k ∈ Finset.univ) : IntegrableOn (g k) s μ :=
    (((hc k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hs
  have hz (k) : ∫ x in s, g k x ∂μ = 0 :=
    integral_directional_zero μ hs (hc k) (tsupport_mul_subset_left.trans η.tsupport_eq.subset) (e k)
  have hf : IntegrableOn (fun x ↦ η x * ‖fderiv ℝ u x‖) s μ := by
    refine ContinuousOn.integrableOn_compact hs ?_
    exact fun x hx ↦ (η.continuous.continuousAt.mul
      (((hu x hx).fderiv_right (m := 0) (by simp)).continuousAt.norm)).continuousWithinAt
  have ha := integrable_finsetSum _ hi
  have hb : IntegrableOn (fun _ ↦ 2*K*T + (2*K*T+1)^2) s μ := integrableOn_const hs.measure_lt_top.ne
  have h₁ := setIntegral_mono_on hf (ha.add hb) isClosed_closedBall.measurableSet
    (fun x hx ↦ flux_estimate e J η u K x ω (hJ x hx) (hj x hx) η.contDiff.contDiffAt
      η.nonneg η.le_one (hu x hx) (hk x hx) (hp x hx) (ht x hx) (he x hx))
  have h₂ := setIntegral_mono_set hf (ae_of_all _ (fun x ↦ mul_nonneg η.nonneg (norm_nonneg _)))
    (Filter.Eventually.of_forall (show closedBall z η.rIn ⊆ s from
      closedBall_subset_closedBall η.rIn_lt_rOut.le))
  have h₃ := h₂.trans h₁
  simp only [Pi.add_apply] at h₃
  rw [integral_add ha hb,integral_finsetSum _ hi,setIntegral_const,smul_eq_mul] at h₃
  simp only [hz,Finset.sum_const_zero,zero_add] at h₃
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h₃
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
  rw [η.one_of_mem_closedBall hx,one_mul]


/-- Uniform local integral bound, quantified before the potential. -/
theorem chart_energy {r : ℝ} (hr : 0 < r) {U : Set E} (ho : IsOpen U)
    (hsub : closedBall z r ⊆ U) (ω : E → Tensor E)
    (hJ : ∀ x ∈ U, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (hω : ContinuousOn ω U) :
    ∃ C : ℝ, ∀ u : E → ℝ, (∀ x ∈ U, ContDiffAt ℝ 2 u x) → (∀ x ∈ U, |u x| ≤ K) →
      (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) →
      (∫ x in closedBall z r, ‖fderiv ℝ u x‖ ∂μ) ≤ C := by
  obtain ⟨δ,hδ,hb⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open ho hsub
  rw [cthickening_closedBall hδ.le hr.le] at hb
  let b : ContDiffBump z := ⟨r,δ+r,hr,by linarith⟩
  let E₀ := stdOrthonormalBasis ℝ E
  have ht : ContinuousOn (bgTrace E₀ J ω) (closedBall z (δ+r)) := by
    have hc : ContinuousOn J (closedBall z (δ+r)) :=
      fun x hx ↦ (hJ x (hb hx)).continuousAt.continuousWithinAt
    have hw := hω.mono hb
    unfold bgTrace
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
      ((hw.clm_apply continuousOn_const).clm_apply (hc.clm_apply continuousOn_const))
  have he : ContinuousOn (errorField E₀ J b) (closedBall z (δ+r)) :=
    fun x hx ↦ (errorField_continuousAt E₀ J b x (hJ x (hb hx))
      b.contDiff.contDiffAt).continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_closedBall _ _).bddAbove_image ht
  obtain ⟨D,hD⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn he
  let T := max L D
  refine ⟨μ.real (closedBall z (δ+r)) * (2*K*T + (2*K*T+1)^2),fun u hu hk hp ↦ ?_⟩
  exact cutoff_energy μ E₀ b K ω (fun x hx ↦ hJ x (hb hx)) (fun x hx ↦ hj x (hb hx))
    (fun x hx ↦ hu x (hb hx)) (fun x hx ↦ hk x (hb hx)) (fun x hx ↦ hp x (hb hx))
    (fun x hx ↦ (hL ⟨x,hx,rfl⟩).trans (le_max_left _ _))
    (fun x hx ↦ (hD x hx).trans (le_max_right _ _))

end MAKH.Abp
