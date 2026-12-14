module

public import MAKH.AbpEnergy

@[expose] public section

/-! The local L² version of the energy estimate in MA §2.2, p. 6.
The positive quadratic term in the equation for the flux also yields
a square-integral bound, without using the compactness conclusion. -/

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  (J : E → E →L[ℝ] E) (η u : E → ℝ) (K : ℝ) (x : E)

private theorem young_flux_sq {a b d C p q T v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ C) (hd : 0 ≤ d) (hp : p ≤ T) (hT : 0 ≤ T)
    (hq : -(d * T) ≤ q) (h : a^2*d^2 - a^2*b*p + a*b*q ≤ v) :
    (a*d)^2/2 ≤ v + (C*T + (C*T)^2/2) := by
  have h₁ : a^2*b*p ≤ C*T := mul_le_mul_of_nonneg_left hp (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hb (pow_le_one₀ ha ha')).trans hb') hT)
  have h₂ : -(a*C*(d*T)) ≤ a*b*q :=
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' ha)
      (mul_nonneg hd hT))).trans_eq (by ring : -(a*b*(d*T)) = a*b*-(d*T)) |>.trans
      (mul_le_mul_of_nonneg_left hq (mul_nonneg ha hb))
  nlinarith only [h,h₁,h₂,sq_nonneg (a*d-C*T)]

theorem flux_estimate_sq [FiniteDimensional ℝ E] (ω : E → Tensor E) (hJ : ContDiffAt ℝ 1 J x)
    (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hk : |u x| ≤ K)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : bgTrace e J ω x ≤ T) (he : ‖errorField e J η x‖ ≤ T) :
    (η x * ‖fderiv ℝ u x‖)^2/2 ≤ (∑ k, fderiv ℝ (flux e J η u K k) x (e k)) +
      (2*K*T + (2*K*T)^2/2) := by
  obtain ⟨h,h'⟩ := abs_le.mp hk
  have hb : 0 ≤ u x + K := by linarith
  refine young_flux_sq hη₀ hη₁ hb (by linarith : u x + K ≤ 2*K) (norm_nonneg _) ht
    ((norm_nonneg _).trans he) ?_ (flux_lower e J η u K x ω hJ hj hη hu hb hp)
  exact (abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)))).1

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  {J : E → E →L[ℝ] E} {z : E} (η : ContDiffBump z) {u : E → ℝ} (K : ℝ)

theorem cutoff_energy_sq (ω : E → Tensor E)
    (hJ : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ closedBall z η.rOut, ∀ X, J x (J x X) = -X)
    (hu : ∀ x ∈ closedBall z η.rOut, ContDiffAt ℝ 2 u x)
    (hk : ∀ x ∈ closedBall z η.rOut, |u x| ≤ K)
    (hp : ∀ x ∈ closedBall z η.rOut, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : ∀ x ∈ closedBall z η.rOut, bgTrace e J ω x ≤ T)
    (he : ∀ x ∈ closedBall z η.rOut, ‖errorField e J η x‖ ≤ T) :
    (∫ x in closedBall z η.rIn, ‖fderiv ℝ u x‖^2 ∂μ) ≤
      2 * (μ.real (closedBall z η.rOut) * (2*K*T + (2*K*T)^2/2)) := by
  let s := closedBall z η.rOut
  let g := fun k x ↦ fderiv ℝ (flux e J η u K k) x (e k)
  have hs := isCompact_closedBall z η.rOut
  have hc (k) := flux_smooth e η K hJ hu k
  have hi (k) (_ : k ∈ Finset.univ) : IntegrableOn (g k) s μ :=
    (((hc k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact hs
  have hz (k) : ∫ x in s, g k x ∂μ = 0 :=
    integral_directional_zero μ hs (hc k) (tsupport_mul_subset_left.trans η.tsupport_eq.subset) (e k)
  have hf : IntegrableOn (fun x ↦ (η x * ‖fderiv ℝ u x‖)^2/2) s μ := by
    refine ContinuousOn.integrableOn_compact hs ?_
    exact fun x hx ↦ (((η.continuous.continuousAt.mul
      (((hu x hx).fderiv_right (m := 0) (by simp)).continuousAt.norm)).pow 2).div_const 2).continuousWithinAt
  have ha := integrable_finsetSum _ hi
  have hb : IntegrableOn (fun _ ↦ 2*K*T + (2*K*T)^2/2) s μ := integrableOn_const hs.measure_lt_top.ne
  have h₁ := setIntegral_mono_on hf (ha.add hb) isClosed_closedBall.measurableSet
    (fun x hx ↦ flux_estimate_sq e J η u K x ω (hJ x hx) (hj x hx) η.contDiff.contDiffAt
      η.nonneg η.le_one (hu x hx) (hk x hx) (hp x hx) (ht x hx) (he x hx))
  have h₂ := setIntegral_mono_set hf (ae_of_all _ (fun x ↦ div_nonneg (sq_nonneg _) zero_le_two))
    (Filter.Eventually.of_forall (show closedBall z η.rIn ⊆ s from
      closedBall_subset_closedBall η.rIn_lt_rOut.le))
  have h₃ := h₂.trans h₁
  simp only [Pi.add_apply] at h₃
  rw [integral_add ha hb,integral_finsetSum _ hi,setIntegral_const,smul_eq_mul] at h₃
  simp only [hz,Finset.sum_const_zero,zero_add] at h₃
  rw [mul_comm 2,← div_le_iff₀ zero_lt_two, ← integral_div]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h₃
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
  rw [η.one_of_mem_closedBall hx,one_mul]


/-- Uniform local integral bound, quantified before the potential. -/
theorem chart_energy_sq {r : ℝ} (hr : 0 < r) {U : Set E} (ho : IsOpen U)
    (hsub : closedBall z r ⊆ U) (ω : E → Tensor E)
    (hJ : ∀ x ∈ U, ContDiffAt ℝ 1 J x)
    (hj : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (hω : ContinuousOn ω U) :
    ∃ C : ℝ, ∀ u : E → ℝ, (∀ x ∈ U, ContDiffAt ℝ 2 u x) → (∀ x ∈ U, |u x| ≤ K) →
      (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) →
      (∫ x in closedBall z r, ‖fderiv ℝ u x‖^2 ∂μ) ≤ C := by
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
  refine ⟨2 * (μ.real (closedBall z (δ+r)) * (2*K*T + (2*K*T)^2/2)),fun u hu hk hp ↦ ?_⟩
  exact cutoff_energy_sq μ E₀ b K ω (fun x hx ↦ hJ x (hb hx)) (fun x hx ↦ hj x (hb hx))
    (fun x hx ↦ hu x (hb hx)) (fun x hx ↦ hk x (hb hx)) (fun x hx ↦ hp x (hb hx))
    (fun x hx ↦ (hL ⟨x,hx,rfl⟩).trans (le_max_left _ _))
    (fun x hx ↦ (hD x hx).trans (le_max_right _ _))

end MAKH.Abp
