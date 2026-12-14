module

public import MAKH.AbpAlgebra
public import MAKH.StrongLocal
public import MAKH.Relative

@[expose] public section

/-!
# The contact point estimate for two potentials (MA §2.2)

The projected coordinate Hessian is dominated by the first form after
paying for the explicit quadratic perturbation and the first derivative
of J. No bound on a second derivative of either potential is used.
-/

noncomputable section

namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ v w : E → ℝ} {x : E} {J : E → E →L[ℝ] E} {ω : E → Tensor E}
  {a ε L k : ℝ}

def difference (φ v : E → ℝ) (ε : ℝ) (y : E) : ℝ := φ y - (1 - ε) * v y

def tilt (φ v : E → ℝ) (ε a : ℝ) (y : E) : ℝ := difference φ v ε y + a * ε * ‖y‖ ^ 2

def projected (j : E →L[ℝ] E) (w : E → ℝ) (x X : E) : ℝ :=
  (fderiv ℝ (fderiv ℝ w) x X X + fderiv ℝ (fderiv ℝ w) x (j X) (j X)) / 2

theorem tilt_smooth (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (tilt φ v ε a) x :=
  (hφ.sub (contDiffAt_const.mul hv)).add
    (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)

private theorem difference_deriv (hφ : DifferentiableAt ℝ φ x)
    (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (difference φ v ε) x = fderiv ℝ φ x - (1-ε) • fderiv ℝ v x :=
  (hφ.hasFDerivAt.sub (hv.hasFDerivAt.const_mul (1-ε))).fderiv

theorem tilt_hessian (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (ε a : ℝ) (X : E) :
    fderiv ℝ (fderiv ℝ (tilt φ v ε a)) x X X =
      fderiv ℝ (fderiv ℝ φ) x X X - (1-ε) * fderiv ℝ (fderiv ℝ v) x X X +
        2 * (a*ε) * ‖X‖^2 := by
  have h : fderiv ℝ (tilt φ v ε a) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ φ y - (1-ε) • fderiv ℝ v y + (a*ε) • (2 • innerSL ℝ y)) := by
    filter_upwards [hφ.eventually (by simp), hv.eventually (by simp)] with y h1 h2
    have h₁ := h1.differentiableAt (by simp)
    have h₂ := h2.differentiableAt (by simp)
    exact ((h₁.hasFDerivAt.sub (h₂.hasFDerivAt.const_mul (1-ε))).add
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (a*ε))).fderiv
  have h₁ := (hφ.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h₂ := (hv.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h₃ := (((innerSL ℝ (E := E)).hasFDerivAt (x := x)).const_smul (2:ℕ)).const_smul (a*ε)
  have hd := ((h₁.sub (h₂.const_smul (1-ε))).add h₃).fderiv
  rw [h.fderiv_eq]
  erw [hd]
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul, two_smul]
  have hi : innerSL ℝ X X = ‖X‖^2 := real_inner_self_eq_norm_sq X
  erw [hi]
  ring

theorem contact_identity (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (ω : E → Tensor E) (ε a : ℝ) (X : E) :
    localForm J ω φ x X (J x X) =
      (1-ε) * localForm J ω v x X (J x X) + ε * ω x X (J x X) +
        projected (J x) (tilt φ v ε a) x X +
        fderiv ℝ (difference φ v ε) x (drift 0 J x X) / 2 -
        a*ε * (‖X‖^2 + ‖J x X‖^2) := by
  have h₁ := real_projection (Γ := 0) (fun _ _ ↦ rfl) hj hφ hJ (fun X Y ↦ ω x X Y) X
  have h₂ := real_projection (Γ := 0) (fun _ _ ↦ rfl) hj hv hJ (fun X Y ↦ ω x X Y) X
  simp only [realHessian, zero_apply, map_zero, sub_zero] at h₁ h₂
  rw [localForm_apply, localForm_apply, projected, tilt_hessian hφ hv, tilt_hessian hφ hv,
    difference_deriv (hφ.differentiableAt (by simp)) (hv.differentiableAt (by simp)),
    sub_apply, smul_apply, smul_eq_mul]
  linear_combination h₁ / 2 - (1-ε) * h₂ / 2

theorem drift_norm (hL : ‖J x‖ ≤ L) (hD : ‖fderiv ℝ J x‖ ≤ L) (X : E) :
    ‖drift 0 J x X‖ ≤ 2 * L^2 * ‖X‖^2 := by
  have hl := (norm_nonneg (J x)).trans hL
  have hj := ((J x).le_opNorm X).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have h (Y Z : E) : ‖fderiv ℝ J x Y Z‖ ≤ L * ‖Y‖ * ‖Z‖ :=
    ((fderiv ℝ J x Y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((fderiv ℝ J x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _))
  simp [drift, covJ]
  refine (norm_sub_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hl (norm_nonneg X))]

theorem contact_projected (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (hL : ‖J x‖ ≤ L) (hD : ‖fderiv ℝ J x‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω x X (J x X))
    (hp : ∀ X, 0 ≤ localForm J ω v x X (J x X))
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ k)
    (hx : x ∈ contactSet (tilt φ v ε a) (a*ε)) (X : E) :
    0 ≤ projected (J x) (tilt φ v ε a) x X ∧
    projected (J x) (tilt φ v ε a) x X ≤ localForm J ω φ x X (J x X) := by
  have hs := (contact_estimates hx (tilt_smooth hφ hv)).1
  refine ⟨div_nonneg (add_nonneg (hs X) (hs (J x X))) zero_le_two, ?_⟩
  have hw : DifferentiableAt ℝ (difference φ v ε) x :=
    (hφ.differentiableAt (by simp)).sub ((hv.differentiableAt (by simp)).const_mul (1-ε))
  have hg := contact_gradient (mul_pos ha hε) hw hx
  have hb := ((fderiv ℝ (difference φ v ε) x).le_opNorm (drift 0 J x X)).trans
    (mul_le_mul hg (drift_norm hL hD X) (norm_nonneg _) (by positivity))
  rw [Real.norm_eq_abs] at hb
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖X‖)).trans (hk X)) hε.le
  have h2 := mul_nonneg (sub_nonneg.mpr hε') (hp X)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (((J x).le_opNorm X).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) 2)
    (mul_pos ha hε).le
  rw [contact_identity hφ hv hJ hj ω ε a]
  linarith only [h1,h2,h3,(abs_le.mp hb).1]


variable [FiniteDimensional ℝ E] {n : ℕ}

theorem gradient_derivative (hw : ContDiffAt ℝ 2 w x) (X Y : E) :
    ⟪fderiv ℝ (gradient w) x X,Y⟫ = fderiv ℝ (fderiv ℝ w) x X Y := by
  let B := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hw.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have he : fderiv ℝ (gradient w) x = B.comp (fderiv ℝ (fderiv ℝ w) x) :=
    (B.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he]
  exact InnerProductSpace.toDual_symm_apply

theorem contact_det_le {b : ℝ} (hw : ContDiffAt ℝ 2 w x) (hx : x ∈ contactSet w b)
    (j : E →L[ℝ] E) (hj : ∀ X, j (j X) = -X)
    (A : Tensor E) (ha : ∀ X Y, A X Y = -A Y X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hle : ∀ X, projected j w x X ≤ A X (j X)) :
    |(fderiv ℝ (gradient w) x).det| ≤ (formOp j A).det := by
  have hs : (fderiv ℝ (gradient w) x).toLinearMap.IsPositive := by
    rw [LinearMap.isPositive_iff]
    constructor
    · intro X Y
      change ⟪fderiv ℝ (gradient w) x X,Y⟫ = ⟪X,fderiv ℝ (gradient w) x Y⟫
      rw [real_inner_comm _ X, gradient_derivative hw, gradient_derivative hw,
        hw.isSymmSndFDerivAt (by simp) X Y]
    · intro X
      change 0 ≤ ⟪fderiv ℝ (gradient w) x X,X⟫
      rw [gradient_derivative hw]
      exact (contact_estimates hx hw).1 X
  apply det_le_of_projected_le hs (formOp_symm j hj A ha ht) j.toLinearMap hj
  intro X
  change (⟪fderiv ℝ (gradient w) x X,X⟫ + ⟪fderiv ℝ (gradient w) x (j X),j X⟫) / 2 ≤
    ⟪formOp j A X,X⟫
  rw [gradient_derivative hw, gradient_derivative hw, formOp_inner]
  exact hle X

/-- Pointwise geometric Jacobian bound. Only the first density occurs.
The second potential enters just through nonnegativity of its real form. -/
theorem contact_det_density (hd : finrank ℝ E = 2*n)
    (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (hL : ‖J x‖ ≤ L) (hD : ‖fderiv ℝ J x‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω x X (J x X))
    (hω : ∀ X Y, ω x X Y = -ω x Y X)
    (ht : ∀ X Y, ω x (J x X) (J x Y) = ω x X Y)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω φ x X (J x X))
    (hpv : ∀ X, 0 ≤ localForm J ω v x X (J x X))
    (χ : Tensor E) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (J x X) (J x Y) = χ X Y)
    (hpχ : ∀ X, X ≠ 0 → 0 < χ X (J x X))
    {c : ℝ} (he : realWedge (localForm J ω φ x) (localForm_skew hω) ^ n =
      c • realWedge χ hs ^ n)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ k)
    (hx : x ∈ contactSet (tilt φ v ε a) (a*ε)) :
    |(fderiv ℝ (gradient (tilt φ v ε a)) x).det| ≤ (formOp (J x) χ).det * c^2 := by
  have hq := contact_projected hφ hv hJ hj hL hD hk hpv hε hε' ha ha' hx
  have h₁ := contact_det_le (tilt_smooth hφ hv) hx _ hj (localForm J ω φ x)
    (localForm_skew hω) (localForm_type hj ht) (fun X ↦ (hq X).2)
  exact h₁.trans_eq (formOp_det hd _ hj _ _ (localForm_skew hω)
    (localForm_type hj ht) hp hs htχ hpχ he)

end MAKH.Abp
