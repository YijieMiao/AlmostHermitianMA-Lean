module

public import MAKH.AbpContact
public import MAKH.IntrinsicPull
public import MAKH.LeviTransition

@[expose] public section

/-!
# Translation and scaling to the unit ball for the contact estimate

The original chart need not be centered at the minimum. The scalar
potential is composed with the change of variables, whereas the
background two-forms are multiplied by the square of the radius.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ v : E → ℝ} {z x : E} {J : E → E →L[ℝ] E} {ω : E → Tensor E}
  {a ε L k R : ℝ}

def rescale (z : E) (R : ℝ) (x : E) := z + R • x

def scaledForm (ω : E → Tensor E) (z : E) (R : ℝ) (x : E) :=
  R^2 • ω (rescale z R x)

theorem rescale_smooth (z : E) (R : ℝ) : ContDiff ℝ 2 (rescale z R) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem rescale_deriv (z : E) (R : ℝ) (x : E) :
    HasFDerivAt (rescale z R) (R • ContinuousLinearMap.id ℝ E) x :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).fun_const_smul R).const_add z

theorem rescale_norm (hR : 0 < R) (hR' : R ≤ 1)
    (hJ : DifferentiableAt ℝ J (rescale z R x))
    (hD : ‖fderiv ℝ J (rescale z R x)‖ ≤ L) :
    ‖fderiv ℝ (J ∘ rescale z R) x‖ ≤ L := by
  rw [(hJ.hasFDerivAt.comp x (rescale_deriv z R x)).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hD)
  rw [norm_smul, Real.norm_of_nonneg hR.le]
  exact (mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le).trans hR'

theorem scaled_localForm (hφ : ContDiffAt ℝ 2 φ (rescale z R x))
    (hJ : DifferentiableAt ℝ J (rescale z R x)) (ω : E → Tensor E) (X Y : E) :
    localForm (J ∘ rescale z R) (scaledForm ω z R) (φ ∘ rescale z R) x X Y =
      R^2 * localForm J ω φ (rescale z R x) X Y := by
  let f := rescale z R
  have hi : ∀ᶠ y in 𝓝 x, ∀ X, fderiv ℝ f y ((J ∘ f) y X) = J (f y) (fderiv ℝ f y X) := by
    refine Eventually.of_forall fun y X ↦ ?_
    simp [f, (rescale_deriv z R y).fderiv]
  rw [localForm_apply, complexHessian_transition (rescale_smooth z R).contDiffAt hφ hJ hi,
    (rescale_deriv z R x).fderiv, scaledForm]
  have h := localForm_apply (J := J) (ω := ω) (u := φ) (rescale z R x) (R • X) (R • Y)
  simp only [map_smul, smul_apply, smul_eq_mul] at h ⊢
  simp only [ContinuousLinearMap.id_apply]
  linear_combination -h

theorem scaledForm_skew (hω : ∀ X Y, ω (rescale z R x) X Y = -ω (rescale z R x) Y X)
    (X Y : E) : scaledForm ω z R x X Y = -scaledForm ω z R x Y X := by
  simp only [scaledForm, smul_apply, smul_eq_mul]
  rw [hω X Y, mul_neg]

theorem scaledForm_type (ht : ∀ X Y, ω (rescale z R x) (J (rescale z R x) X)
      (J (rescale z R x) Y) = ω (rescale z R x) X Y) (X Y : E) :
    scaledForm ω z R x ((J ∘ rescale z R) x X) ((J ∘ rescale z R) x Y) =
      scaledForm ω z R x X Y := by
  simp only [scaledForm, smul_apply, Function.comp_apply, ht]

variable [FiniteDimensional ℝ E] {n : ℕ} {χ : E → Tensor E}

/-- Pull a genuine top-form identity back along the affine change of chart. -/
theorem scaled_density (hφ : ContDiffAt ℝ 2 φ (rescale z R x))
    (hJ : DifferentiableAt ℝ J (rescale z R x))
    (hω : ∀ X Y, ω (rescale z R x) X Y = -ω (rescale z R x) Y X)
    (hs : ∀ X Y, χ (rescale z R x) X Y = -χ (rescale z R x) Y X)
    {c : ℝ} (he : realWedge (localForm J ω φ (rescale z R x)) (localForm_skew hω) ^ n =
      c • realWedge (χ (rescale z R x)) hs ^ n) :
    realWedge (localForm (J ∘ rescale z R) (scaledForm ω z R) (φ ∘ rescale z R) x)
      (localForm_skew (scaledForm_skew hω)) ^ n =
      c • realWedge (scaledForm χ z R x) (scaledForm_skew hs) ^ n := by
  refine realWedge_pull_smul _ _ _ _ _ _ _ _ (R • ContinuousLinearMap.id ℝ E) ?_ ?_ he
  · intro X Y
    rw [scaled_localForm hφ hJ]
    simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring
  · intro X Y
    simp only [scaledForm, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    ring

/-- Coordinate Jacobian bound on a moving unit ball. All geometric inputs
refer to the original point z+Rx, except the explicit factor in the reference form. -/
theorem scaled_contact_det (hd : finrank ℝ E = 2*n) (hR : 0 < R) (hR' : R ≤ 1)
    (hφ : ContDiffAt ℝ 2 φ (rescale z R x)) (hv : ContDiffAt ℝ 2 v (rescale z R x))
    (hJ : DifferentiableAt ℝ J (rescale z R x))
    (hj : ∀ X, J (rescale z R x) (J (rescale z R x) X) = -X)
    (hL : ‖J (rescale z R x)‖ ≤ L) (hD : ‖fderiv ℝ J (rescale z R x)‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω (rescale z R x) X (J (rescale z R x) X))
    (hω : ∀ X Y, ω (rescale z R x) X Y = -ω (rescale z R x) Y X)
    (ht : ∀ X Y, ω (rescale z R x) (J (rescale z R x) X) (J (rescale z R x) Y) =
      ω (rescale z R x) X Y)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω φ (rescale z R x) X (J (rescale z R x) X))
    (hpv : ∀ X, X ≠ 0 → 0 < localForm J ω v (rescale z R x) X (J (rescale z R x) X))
    (hs : ∀ X Y, χ (rescale z R x) X Y = -χ (rescale z R x) Y X)
    (htχ : ∀ X Y, χ (rescale z R x) (J (rescale z R x) X) (J (rescale z R x) Y) =
      χ (rescale z R x) X Y)
    (hpχ : ∀ X, X ≠ 0 → 0 < χ (rescale z R x) X (J (rescale z R x) X))
    {c : ℝ} (he : realWedge (localForm J ω φ (rescale z R x)) (localForm_skew hω) ^ n =
      c • realWedge (χ (rescale z R x)) hs ^ n)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ R^2*k)
    (hx : x ∈ contactSet (tilt (φ ∘ rescale z R) (v ∘ rescale z R) ε a) (a*ε)) :
    |(fderiv ℝ (gradient (tilt (φ ∘ rescale z R) (v ∘ rescale z R) ε a)) x).det| ≤
      (formOp (J (rescale z R x)) (R^2 • χ (rescale z R x))).det * c^2 := by
  have hr := (rescale_smooth z R).contDiffAt (x := x)
  refine contact_det_density hd (hφ.comp x hr) (hv.comp x hr)
    (hJ.comp x (rescale_deriv z R x).differentiableAt) hj hL (rescale_norm hR hR' hJ hD)
    ?_ (scaledForm_skew hω) (scaledForm_type ht) ?_ ?_
    (scaledForm χ z R x) (scaledForm_skew hs) (scaledForm_type htχ) ?_
    (scaled_density hφ hJ hω hs he) hε hε' ha ha' hx
  · intro X
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk X) (sq_nonneg R)
  · intro X hX
    rw [scaled_localForm hφ hJ]
    exact mul_pos (pow_pos hR 2) (hp X hX)
  · intro X
    by_cases hX : X = 0
    · simp [hX]
    rw [scaled_localForm hv hJ]
    exact (mul_pos (pow_pos hR 2) (hpv X hX)).le
  · intro X hX
    exact mul_pos (pow_pos hR 2) (hpχ X hX)

end MAKH.Abp
