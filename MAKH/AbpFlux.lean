module

public import MAKH.AbpContact
public import MAKH.AbpRellich
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# A coordinate energy identity

For the real orthonormal basis e, the principal matrix is I+JJᵀ.
The flux is η²(u+K)(I+JJᵀ)Du. Its divergence contains an elliptic
positive term, a trace of the almost complex Hessian and explicit
first order errors depending only on the cutoff and the background.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  (J : E → E →L[ℝ] E) (η u : E → ℝ) (K : ℝ) (x : E)

/-- k-th column of I + J Jᵀ. -/
def column (k : ι) (y : E) : E := e k + ∑ i, ⟪e k,J y (e i)⟫ • J y (e i)

/-- k-th component of the localized flux. -/
def flux (k : ι) (y : E) : ℝ :=
  η y * (η y * ((u y + K) * fderiv ℝ u y (column e J k y)))

def errorField (x : E) : E :=
  ∑ k, ((2 * fderiv ℝ η x (e k)) • column e J k x +
    η x • (fderiv ℝ (column e J k) x (e k) - drift 0 J x (e k)))

theorem column_smooth (hJ : ContDiffAt ℝ 1 J x) (k : ι) :
    ContDiffAt ℝ 1 (column e J k) x := by
  unfold column
  refine contDiffAt_const.add (ContDiffAt.sum (fun i _ ↦ ?_))
  exact (contDiffAt_const.inner ℝ (hJ.clm_apply contDiffAt_const)).smul
    (hJ.clm_apply contDiffAt_const)

theorem errorField_continuousAt (hJ : ContDiffAt ℝ 1 J x) (hη : ContDiffAt ℝ 1 η x) :
    ContinuousAt (errorField e J η) x := by
  have hc := hJ.continuousAt
  have hd := (hJ.fderiv_right (m := 0) (by simp)).continuousAt
  have he := hη.continuousAt
  have hf := (hη.fderiv_right (m := 0) (by simp)).continuousAt
  unfold errorField
  refine tendsto_finsetSum _ (fun k _ ↦ ?_)
  have h := column_smooth e J x hJ k
  have hc' := h.continuousAt
  have hd' := (h.fderiv_right (m := 0) (by simp)).continuousAt
  simp only [drift, covJ, zero_apply,map_zero,add_zero,sub_zero]
  apply ContinuousAt.tendsto
  fun_prop

theorem sum_column (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ k, H (e k) (column e J k x) =
      ∑ i, (H (e i) (e i) + H (J x (e i)) (J x (e i))) := by
  simp only [column,map_add,map_sum,map_smul,smul_eq_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have h := congrArg (fun y ↦ H y (J x (e i))) (e.sum_repr' (J x (e i)))
  simpa only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul] using h

theorem column_coercive [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) :
    ‖L‖^2 ≤ ∑ k, L (e k) * L (column e J k x) := by
  have h := sum_column e J x (L.smulRight L)
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] at h
  rw [h]
  suffices ∑ k, L (e k) * L (e k) = ‖L‖^2 by
    rw [this]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  let v := (InnerProductSpace.toDual ℝ E).symm L
  have ha (y) : ⟪v,y⟫ = L y := by simp [v, ← InnerProductSpace.toDual_apply_apply]
  have hb := e.sum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq,show ‖v‖ = ‖L‖ from LinearIsometryEquiv.norm_map _ _] at hb
  refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) hb
  rw [real_inner_comm v,ha]

theorem flux_deriv (hJ : ContDiffAt ℝ 1 J x) (hη : ContDiffAt ℝ 1 η x)
    (hu : ContDiffAt ℝ 2 u x) (k : ι) :
    fderiv ℝ (flux e J η u K k) x (e k) =
      η x ^ 2 * (fderiv ℝ u x (e k) * fderiv ℝ u x (column e J k x)) +
      η x ^ 2 * (u x + K) * (fderiv ℝ (fderiv ℝ u) x (e k) (column e J k x) +
        fderiv ℝ u x (drift 0 J x (e k))) +
      η x * (u x + K) * fderiv ℝ u x ((2 * fderiv ℝ η x (e k)) • column e J k x +
        η x • (fderiv ℝ (column e J k) x (e k) - drift 0 J x (e k))) := by
  have ha := hη.differentiableAt_one.hasFDerivAt
  have hb := (hu.differentiableAt (by simp)).hasFDerivAt
  have hc := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have hd := (column_smooth e J x hJ k).differentiableAt_one.hasFDerivAt
  unfold flux
  erw [(ha.mul (ha.mul ((hb.add_const K).mul (hc.clm_apply hd)))).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Pi.mul_apply,map_smul,map_sub,map_add]
  ring


def bgTrace (ω : E → Tensor E) (x : E) := ∑ i, 2 * ω x (e i) (J x (e i))

theorem flux_lower [FiniteDimensional ℝ E] (ω : E → Tensor E) (hJ : ContDiffAt ℝ 1 J x)
    (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hu : ContDiffAt ℝ 2 u x) (hk : 0 ≤ u x + K)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X)) :
    η x ^ 2 * ‖fderiv ℝ u x‖^2 - η x ^ 2 * (u x + K) * bgTrace e J ω x +
      η x * (u x + K) * fderiv ℝ u x (errorField e J η x) ≤
      ∑ k, fderiv ℝ (flux e J η u K k) x (e k) := by
  have ht : -bgTrace e J ω x ≤ ∑ k,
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
  simp_rw [flux_deriv e J η u K x hJ hη hu]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,← map_sum,sub_eq_add_neg, ← mul_neg]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (column_coercive e J x _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) hk))) le_rfl

private theorem young_flux {a b d C p q T v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ C) (hd : 0 ≤ d) (hp : p ≤ T) (hT : 0 ≤ T)
    (hq : -(d * T) ≤ q) (h : a^2*d^2 - a^2*b*p + a*b*q ≤ v) :
    a*d ≤ v + (C*T + (C*T+1)^2) := by
  have h₁ : a^2*b*p ≤ C*T := mul_le_mul_of_nonneg_left hp (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hb (pow_le_one₀ ha ha')).trans hb') hT)
  have h₂ : -(a*C*(d*T)) ≤ a*b*q :=
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' ha)
      (mul_nonneg hd hT))).trans_eq (by ring : -(a*b*(d*T)) = a*b*-(d*T)) |>.trans
      (mul_le_mul_of_nonneg_left hq (mul_nonneg ha hb))
  nlinarith only [h,h₁,h₂,sq_nonneg (a*d-(C*T+1)/2),sq_nonneg (C*T+1)]

theorem flux_estimate [FiniteDimensional ℝ E] (ω : E → Tensor E) (hJ : ContDiffAt ℝ 1 J x)
    (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hk : |u x| ≤ K)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : bgTrace e J ω x ≤ T) (he : ‖errorField e J η x‖ ≤ T) :
    η x * ‖fderiv ℝ u x‖ ≤ (∑ k, fderiv ℝ (flux e J η u K k) x (e k)) +
      (2*K*T + (2*K*T+1)^2) := by
  obtain ⟨h,h'⟩ := abs_le.mp hk
  have hb : 0 ≤ u x + K := by linarith
  refine young_flux hη₀ hη₁ hb (by linarith : u x + K ≤ 2*K) (norm_nonneg _) ht
    ((norm_nonneg _).trans he) ?_ (flux_lower e J η u K x ω hJ hj hη hu hb hp)
  exact (abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)))).1

end MAKH.Abp
