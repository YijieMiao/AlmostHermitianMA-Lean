module

public import MAKH.AbpEnergy
public import MAKH.CTWZero

@[expose] public section

/-! A local integral bound for the derivative of log(1-u).
Testing by η²/(1-u) needs only u ≤ 0, unlike testing by η²(u+K).
This version of the estimate does not invoke a Green kernel. -/

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  (J : E → E →L[ℝ] E) (η u : E → ℝ) (x : E)

def logFlux (k : ι) (y : E) : ℝ :=
  η y * (η y * ((1 - u y)⁻¹ * fderiv ℝ u y (column e J k y)))

private theorem logFlux_deriv (hJ : ContDiffAt ℝ 1 J x) (hη : ContDiffAt ℝ 1 η x)
    (hu : ContDiffAt ℝ 2 u x) (hk : u x ≤ 0) (k : ι) :
    fderiv ℝ (logFlux e J η u k) x (e k) =
      η x ^ 2 * ((1-u x)⁻¹)^2 * (fderiv ℝ u x (e k) * fderiv ℝ u x (column e J k x)) +
      η x ^ 2 * (1-u x)⁻¹ * (fderiv ℝ (fderiv ℝ u) x (e k) (column e J k x) +
        fderiv ℝ u x (drift 0 J x (e k))) +
      η x * (1-u x)⁻¹ * fderiv ℝ u x ((2 * fderiv ℝ η x (e k)) • column e J k x +
        η x • (fderiv ℝ (column e J k) x (e k) - drift 0 J x (e k))) := by
  have ha := hη.differentiableAt_one.hasFDerivAt
  have hb := (hu.differentiableAt (by simp)).hasFDerivAt
  have hc := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have hd := (column_smooth e J x hJ k).differentiableAt_one.hasFDerivAt
  have hi := (hasDerivAt_inv (by linarith : 1 - u x ≠ 0)).comp_hasFDerivAt x (hb.const_sub 1)
  unfold logFlux
  erw [(ha.mul (ha.mul (hi.mul (hc.clm_apply hd)))).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,neg_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Pi.mul_apply,map_smul,map_sub,map_add,
    Function.comp_apply,← inv_pow]
  ring

theorem logFlux_estimate [FiniteDimensional ℝ E] (ω : E → Tensor E)
    (hJ : ContDiffAt ℝ 1 J x) (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hk : u x ≤ 0)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : bgTrace e J ω x ≤ T) (he : ‖errorField e J η x‖ ≤ T) :
    η x * ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ≤
      (∑ k, fderiv ℝ (logFlux e J η u k) x (e k)) + (T + (T+1)^2) := by
  have hs : -bgTrace e J ω x ≤ ∑ k,
      (fderiv ℝ (fderiv ℝ u) x (e k) (column e J k x) +
        fderiv ℝ u x (drift 0 J x (e k))) := by
    rw [Finset.sum_add_distrib,sum_column,← Finset.sum_add_distrib,bgTrace,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := real_projection (Γ := 0) (fun _ _ ↦ rfl) hj hu hJ.differentiableAt_one
      (fun X Y ↦ ω x X Y) (e i)
    have p := hp (e i) (e.orthonormal.ne_zero i)
    simp only [localForm_apply] at p
    simp only [realHessian,zero_apply,map_zero,sub_zero] at h
    linarith only [h,p]
  have ha : 0 < 1 - u x := by linarith
  let t := (1-u x)⁻¹
  have ht₀ : 0 ≤ t := (inv_pos.mpr ha).le
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hT := (norm_nonneg _).trans he
  have hsmall := (mul_le_of_le_one_left ht₀ (pow_le_one₀ hη₀ hη₁ (n := 2))).trans ht₁
  have hlarge := mul_le_mul_of_nonneg_left ((neg_le_neg ht).trans hs)
    (mul_nonneg (sq_nonneg (η x)) ht₀)
  have herr : -(‖fderiv ℝ u x‖ * T) ≤ fderiv ℝ u x (errorField e J η x) :=
    (abs_le.mp (by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ u x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left he (norm_nonneg _)))).1
  have hb := mul_le_mul_of_nonneg_left herr (mul_nonneg hη₀ ht₀)
  have hc := mul_le_mul_of_nonneg_left (column_coercive e J x (fderiv ℝ u x))
    (mul_nonneg (sq_nonneg (η x)) (sq_nonneg t))
  have hd := (((hu.differentiableAt (by simp)).hasFDerivAt.const_sub 1).log ha.ne').fderiv
  rw [hd,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg ht₀]
  simp_rw [logFlux_deriv e J η u x hJ hη hu hk]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,← map_sum]
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hT
  unfold errorField at hb
  unfold t at *
  nlinarith only [hlarge,hsmall',hb,hc,
    sq_nonneg (η x*(1-u x)⁻¹*‖fderiv ℝ u x‖ - (T+1)/2),sq_nonneg (T+1)]

section Estimate

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {J : E → E →L[ℝ] E} {z : E} (η : ContDiffBump z) {u : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem logFlux_smooth (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, u x ≤ 0) (k : ι) :
    ContDiff ℝ 1 (logFlux e J η u k) := by
  unfold logFlux
  refine cutoff_contDiff η fun x hx ↦ ?_
  have hi : ContDiffAt ℝ 1 (fun y ↦ (1-u y)⁻¹) x :=
    (contDiffAt_const.sub ((hu x hx).of_le (by simp))).inv (by
      change 1 - u x ≠ 0
      linarith [hk x hx])
  exact η.contDiff.contDiffAt.mul (hi.mul
    (((hu x hx).fderiv_right (m := 1) le_rfl).clm_apply (column_smooth e J x (hJ x hx) k)))

theorem log_cutoff_energy (ω : E → Tensor E)
    (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ closedBall z η.rOut, ∀ X, J x (J x X) = -X)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, u x ≤ 0)
    (hp : ∀ x ∈ closedBall z η.rOut, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : ∀ x ∈ closedBall z η.rOut, bgTrace e J ω x ≤ T)
    (he : ∀ x ∈ closedBall z η.rOut, ‖errorField e J η x‖ ≤ T) :
    (∫ x in closedBall z η.rIn, ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ∂μ) ≤
      μ.real (closedBall z η.rOut) * (T + (T+1)^2) := by
  let s := closedBall z η.rOut
  let g := fun k x ↦ fderiv ℝ (logFlux e J η u k) x (e k)
  have hs := isCompact_closedBall z η.rOut
  have hc (k) := logFlux_smooth e η hJ hu hk k
  have hi (k) (_ : k ∈ Finset.univ) : IntegrableOn (g k) s μ :=
    (((hc k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hs
  have hz (k) : ∫ x in s, g k x ∂μ = 0 :=
    integral_directional_zero μ hs (hc k) (tsupport_mul_subset_left.trans η.tsupport_eq.subset) (e k)
  have hf : IntegrableOn (fun x ↦ η x * ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖) s μ := by
    refine ContinuousOn.integrableOn_compact hs ?_
    intro x hx
    have hl : ContDiffAt ℝ 2 (fun y ↦ Real.log (1-u y)) x :=
      (contDiffAt_const.sub (hu x hx)).log (by
        change 1 - u x ≠ 0
        linarith [hk x hx])
    exact (η.continuous.continuousAt.mul
      ((hl.fderiv_right (m := 0) (by simp)).continuousAt.norm)).continuousWithinAt
  have ha := integrable_finsetSum _ hi
  have hb : IntegrableOn (fun _ ↦ T + (T+1)^2) s μ := integrableOn_const hs.measure_lt_top.ne
  have h₁ := setIntegral_mono_on hf (ha.add hb) isClosed_closedBall.measurableSet
    (fun x hx ↦ logFlux_estimate e J η u x ω (hJ x hx) (hj x hx) η.contDiff.contDiffAt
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


set_option maxHeartbeats 600000 in
/-- Uniform local integral bound, quantified before the potential. -/
theorem log_chart_energy {r : ℝ} (hr : 0 < r) {U : Set E} (ho : IsOpen U)
    (hsub : closedBall z r ⊆ U) (ω : E → Tensor E)
    (hJ : ∀ x ∈ U, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (hω : ContinuousOn ω U) :
    ∃ C : ℝ, ∀ u : E → ℝ, (∀ x ∈ U, ContDiffAt ℝ 2 u x) → (∀ x ∈ U, u x ≤ 0) →
      (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) →
      (∫ x in closedBall z r, ‖fderiv ℝ (fun y ↦ Real.log (1-u y)) x‖ ∂μ) ≤ C := by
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
  refine ⟨μ.real (closedBall z (δ+r)) * (T + (T+1)^2),fun u hu hk hp ↦ ?_⟩
  exact log_cutoff_energy E₀ μ b ω (fun x hx ↦ hJ x (hb hx)) (fun x hx ↦ hj x (hb hx))
    (fun x hx ↦ hu x (hb hx)) (fun x hx ↦ hk x (hb hx)) (fun x hx ↦ hp x (hb hx))
    (fun x hx ↦ (hL ⟨x,hx,rfl⟩).trans (le_max_left _ _))
    (fun x hx ↦ (hD x hx).trans (le_max_right _ _))

end Estimate
end MAKH.Abp
