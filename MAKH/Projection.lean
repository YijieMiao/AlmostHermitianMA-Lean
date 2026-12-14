module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real projection of the almost complex Hessian (MA, §§1 and 2.1)

These are chart calculations. The Christoffel coefficients Γ are evaluated at one
point, but the endomorphism J is a function on a neighbourhood of that point.
Only the value of J² at that point and the symmetry of Γ enter the calculation.
No integrability assumption, choice of normal coordinates, or bound on dJ is used.
-/

noncomputable section

open Filter Topology

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → ℝ} {x : E} {J : E → E →L[ℝ] E}

/-- The one-form `-du ∘ J`. -/
def dc (J : E → E →L[ℝ] E) (u : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  -((fderiv ℝ u x).comp (J x))

/-- Exterior derivative of `dc` on two vectors. See `ddc_eq_extDeriv`. -/
def ddc (J : E → E →L[ℝ] E) (u : E → ℝ) (x X Y : E) : ℝ :=
  fderiv ℝ (dc J u) x X Y - fderiv ℝ (dc J u) x Y X

/-- Projection to type (1,1). -/
def type11 (j : E →L[ℝ] E) (η : E → E → ℝ) (X Y : E) : ℝ :=
  (η X Y + η (j X) (j Y)) / 2

/-- The paper's normalization of the almost complex Hessian as a real two-form. -/
def complexHessian (J : E → E →L[ℝ] E) (u : E → ℝ) (x X Y : E) : ℝ :=
  type11 (J x) (ddc J u x) X Y / 2

/-- Covariant Hessian in coordinates at x. -/
def realHessian (Γ : E →L[ℝ] E →L[ℝ] E) (u : E → ℝ) (x X Y : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x X Y - fderiv ℝ u x (Γ X Y)

/-- Covariant derivative of J on constant coordinate vectors. -/
def covJ (Γ : E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E) (x X Y : E) : E :=
  fderiv ℝ J x X Y + Γ X (J x Y) - J x (Γ X Y)

/-- The quadratic drift B in the real projection formula. -/
def drift (Γ : E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E) (x X : E) : E :=
  covJ Γ J x (J x X) X - covJ Γ J x X (J x X)

private theorem du_differentiable (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one

/-- The coordinate expression for ddc agrees with Mathlib's exterior derivative. -/
theorem ddc_eq_extDeriv (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) (X Y : E) :
    ddc J u x X Y =
      extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (dc J u y)) x
        (fun i : Fin 2 ↦ if i = 0 then X else Y) := by
  have hdc : DifferentiableAt ℝ (dc J u) x := ((du_differentiable hu).clm_comp hJ).fun_neg
  have hω : DifferentiableAt ℝ
      (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (dc J u y)) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).differentiableAt.comp x hdc
  rw [extDeriv_apply hω, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    ← sub_eq_add_neg]
  change _ = fderiv ℝ (fun z ↦ dc J u z Y) x X - fderiv ℝ (fun z ↦ dc J u z X) x Y
  rw [fderiv_clm_apply hdc (differentiableAt_const Y),
    fderiv_clm_apply hdc (differentiableAt_const X)]
  simp [ddc]

variable {Γ : E →L[ℝ] E →L[ℝ] E}

/-- Differentiating the one-form includes the derivative of the varying J. -/
theorem covariant_dc (Γ : E →L[ℝ] E →L[ℝ] E) (hu : ContDiffAt ℝ 2 u x)
    (hJ : DifferentiableAt ℝ J x) (X Y : E) :
    fderiv ℝ (dc J u) x X Y - dc J u x (Γ X Y) =
      -realHessian Γ u x X (J x Y) - fderiv ℝ u x (covJ Γ J x X Y) := by
  unfold dc realHessian covJ
  rw [fderiv_fun_neg, fderiv_clm_comp (du_differentiable hu) hJ]
  simp
  ring

theorem drift_J (Γ : E →L[ℝ] E →L[ℝ] E) (hJJ : ∀ X, J x (J x X) = -X) (X : E) :
    drift Γ J x (J x X) = drift Γ J x X := by
  simp [drift, covJ, hJJ]
  abel

theorem complexHessian_symm (hJJ : ∀ X, J x (J x X) = -X) (X Y : E) :
    complexHessian J u x X (J x Y) = complexHessian J u x Y (J x X) := by
  simp [complexHessian, type11, ddc, hJJ]
  ring

theorem complexHessian_J (hJJ : ∀ X, J x (J x X) = -X) (X Y : E) :
    complexHessian J u x (J x X) (J x Y) = complexHessian J u x X Y := by
  simp [complexHessian, type11, ddc, hJJ]
  ring

theorem complexHessian_diag (hJJ : ∀ X, J x (J x X) = -X) (X : E) :
    2 * complexHessian J u x X (J x X) = ddc J u x X (J x X) := by
  simp [complexHessian, type11, ddc, hJJ]
  ring

theorem realHessian_symm (hΓ : ∀ X Y, Γ X Y = Γ Y X)
    (hu : ContDiffAt ℝ 2 u x) (X Y : E) :
    realHessian Γ u x X Y = realHessian Γ u x Y X := by
  unfold realHessian
  rw [hΓ X Y, hu.isSymmSndFDerivAt (by simp) X Y]

/-- Alternation cancels the connection term by torsion freeness. -/
theorem ddc_diag (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hJJ : ∀ X, J x (J x X) = -X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) (X : E) :
    ddc J u x X (J x X) =
      realHessian Γ u x X X + realHessian Γ u x (J x X) (J x X) +
        fderiv ℝ u x (drift Γ J x X) := by
  have h₁ := covariant_dc Γ hu hJ X (J x X)
  have h₂ := covariant_dc Γ hu hJ (J x X) X
  have hneg : realHessian Γ u x X (-X) = -realHessian Γ u x X X := by
    simp [realHessian]
    ring
  rw [hΓ X (J x X), hJJ, hneg] at h₁
  rw [ddc, drift, map_sub]
  linarith only [h₁, h₂]

/-- Formula (realprojection) with background metric g(X,X) = ω(X,JX). -/
theorem real_projection (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hJJ : ∀ X, J x (J x X) = -X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) (ω : E → E → ℝ) (X : E) :
    2 * (ω X (J x X) + complexHessian J u x X (J x X)) =
      2 * ω X (J x X) + realHessian Γ u x X X + realHessian Γ u x (J x X) (J x X) +
        fderiv ℝ u x (drift Γ J x X) := by
  rw [mul_add, complexHessian_diag hJJ, ddc_diag hΓ hJJ hu hJ]
  ring

/-- Summing over any family; for an adapted orthonormal frame the terms on the
right are half the real Hessian trace and the derivative in direction Z₀. -/
theorem trace_projection (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hJJ : ∀ X, J x (J x X) = -X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) {n : ℕ} (e : Fin n → E) :
    ∑ i, complexHessian J u x (e i) (J x (e i)) =
      (∑ i, (realHessian Γ u x (e i) (e i) + realHessian Γ u x (J x (e i)) (J x (e i)))) / 2 +
        fderiv ℝ u x ((2 : ℝ)⁻¹ • ∑ i, drift Γ J x (e i)) := by
  have hi (i : Fin n) : complexHessian J u x (e i) (J x (e i)) =
      (realHessian Γ u x (e i) (e i) + realHessian Γ u x (J x (e i)) (J x (e i)) +
        fderiv ℝ u x (drift Γ J x (e i))) / 2 := by
    rw [← ddc_diag hΓ hJJ hu hJ, ← complexHessian_diag hJJ]
    ring
  simp_rw [hi, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, map_smul, map_sum, smul_eq_mul]
  ring

/- Restricting to real lines turns the second derivative test into a sign
condition on the full quadratic form, even for a non-strict extremum. -/
private theorem second_deriv_nonpos {g : ℝ → ℝ} (hg : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hg.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 0] (fun _ ↦ g 0) := by
    filter_upwards [hg, hmin] with t ht ht'
    exact le_antisymm ht ht'
  have hz := hconst.deriv.deriv_eq
  simp at hz
  exact (ne_of_gt hpos) hz

/-- Second derivative of the restriction of u to a line. -/
theorem deriv_deriv_line (hu : ContDiffAt ℝ 2 u x) (X : E) :
    deriv (deriv (fun t : ℝ ↦ u (x + t • X))) 0 =
      fderiv ℝ (fderiv ℝ u) x X X := by
  let l : ℝ → E := fun t ↦ x + t • X
  have hl (t : ℝ) : HasDerivAt l X t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const X).const_add x
  have he : deriv (u ∘ l) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ fderiv ℝ u (l t) X) := by
    have ht : Tendsto l (𝓝 0) (𝓝 x) := by
      simpa [l] using (hl 0).continuousAt.tendsto
    filter_upwards [ht.eventually (hu.eventually (by simp))] with t h
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := (du_differentiable hu).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) (by simp [l])
  have hd' := hd.clm_apply (hasDerivAt_const (0 : ℝ) X)
  change deriv (deriv (u ∘ l)) 0 = _
  rw [he.deriv_eq]
  simpa [Function.comp_def, l] using hd'.deriv

theorem realHessian_nonpos (Γ : E →L[ℝ] E →L[ℝ] E) (hu : ContDiffAt ℝ 2 u x)
    (hmax : IsLocalMax u x) (X : E) : realHessian Γ u x X X ≤ 0 := by
  let l : ℝ → E := fun t ↦ x + t • X
  have hl : ContinuousAt l 0 := by unfold l; fun_prop
  have hmax' : IsLocalMax u (l 0) := by simpa [l] using hmax
  have hz := second_deriv_nonpos (hmax'.comp_continuous hl) (hu.continuousAt.comp_of_eq hl
    (by simp [l]))
  rw [realHessian, hmax.fderiv_eq_zero, zero_apply, sub_zero,
    ← deriv_deriv_line hu]
  exact hz

theorem realHessian_nonneg (Γ : E →L[ℝ] E →L[ℝ] E) (hu : ContDiffAt ℝ 2 u x)
    (hmin : IsLocalMin u x) (X : E) : 0 ≤ realHessian Γ u x X X := by
  have hn := realHessian_nonpos Γ hu.neg hmin.neg X
  have hneg : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ ↦ fderiv_neg
  change realHessian Γ (-u) x X X ≤ 0 at hn
  unfold realHessian at hn ⊢
  rw [hneg, fderiv_neg] at hn
  simp [hmin.fderiv_eq_zero] at hn ⊢
  exact hn

theorem complexHessian_nonpos (hJJ : ∀ X, J x (J x X) = -X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (hmax : IsLocalMax u x) (X : E) : complexHessian J u x X (J x X) ≤ 0 := by
  have hΓ : ∀ X Y, (0 : E →L[ℝ] E →L[ℝ] E) X Y = (0 : E →L[ℝ] E →L[ℝ] E) Y X :=
    fun _ _ ↦ rfl
  have h := complexHessian_diag (u := u) hJJ X
  rw [ddc_diag hΓ hJJ hu hJ, hmax.fderiv_eq_zero, zero_apply] at h
  linarith only [h, realHessian_nonpos 0 hu hmax X, realHessian_nonpos 0 hu hmax (J x X)]

theorem complexHessian_nonneg (hJJ : ∀ X, J x (J x X) = -X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (hmin : IsLocalMin u x) (X : E) : 0 ≤ complexHessian J u x X (J x X) := by
  have hΓ : ∀ X Y, (0 : E →L[ℝ] E →L[ℝ] E) X Y = (0 : E →L[ℝ] E →L[ℝ] E) Y X :=
    fun _ _ ↦ rfl
  have h := complexHessian_diag (u := u) hJJ X
  rw [ddc_diag hΓ hJJ hu hJ, hmin.fderiv_eq_zero, zero_apply] at h
  linarith only [h, realHessian_nonneg 0 hu hmin X, realHessian_nonneg 0 hu hmin (J x X)]


section Trace

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Basis independence for the trace of an arbitrary vector-valued bilinear map. -/
theorem trace_bilinear (T : V →L[ℝ] V →L[ℝ] W)
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V) :
    ∑ i, T (b i) (b i) = ∑ j, T (c j) (c j) := by
  calc
    _ = ∑ i, ∑ j, ⟪c j, b i⟫ • T (c j) (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := congrArg (T.flip (b i)) (c.sum_repr' (b i))
      simpa [map_sum] using h.symm
    _ = ∑ j, ∑ i, ⟪c j, b i⟫ • T (c j) (b i) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrArg (T (c j)) (b.sum_repr' (c j))
      simpa only [map_sum, map_smul, real_inner_comm (c j)] using h

/-- The Christoffel correction to dJ, bundled as a bilinear map. -/
def covJMap (Γ : E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ J x + ((compL ℝ E E E).flip (J x)).comp Γ - ((compL ℝ E E E) (J x)).comp Γ

/-- A bilinear map with diagonal B. Symmetrizing it has the same trace. -/
def driftMap (Γ : E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  (covJMap Γ J x).comp (J x) - ((compL ℝ E E E).flip (J x)).comp (covJMap Γ J x)

theorem driftMap_diag (Γ : E →L[ℝ] E →L[ℝ] E) (J : E → E →L[ℝ] E) (x X : E) :
    driftMap Γ J x X X = drift Γ J x X := rfl

variable {v : V → ℝ} {y : V} {I : V → V →L[ℝ] V} {G : V →L[ℝ] V →L[ℝ] V} {n : ℕ}

/-- The drift vector Z₀ in any adapted frame is one quarter of the real trace
computed in *any* orthonormal basis. -/
theorem drift_trace (G : V →L[ℝ] V →L[ℝ] V) (hII : ∀ X, I y (I y X) = -X)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (he : ∀ i, e (.inr i) = I y (e (.inl i))) (b : OrthonormalBasis ι ℝ V) :
    (2 : ℝ)⁻¹ • ∑ i, drift G I y (e (.inl i)) =
      (4 : ℝ)⁻¹ • ∑ i, drift G I y (b i) := by
  have ht := trace_bilinear (driftMap G I y) e b
  simp_rw [driftMap_diag, Fintype.sum_sum_type, he, drift_J G hII] at ht
  rw [← ht, ← two_smul ℝ, smul_smul]
  congr 1
  ring

/-- Complex trace in an adapted frame versus real traces in any orthonormal basis. -/
theorem trace_projection_orthonormal (hG : ∀ X Y, G X Y = G Y X)
    (hII : ∀ X, I y (I y X) = -X) (hv : ContDiffAt ℝ 2 v y) (hI : DifferentiableAt ℝ I y)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (he : ∀ i, e (.inr i) = I y (e (.inl i))) (b : OrthonormalBasis ι ℝ V) :
    ∑ i, complexHessian I v y (e (.inl i)) (I y (e (.inl i))) =
      (∑ i, realHessian G v y (b i) (b i)) / 2 +
        fderiv ℝ v y ((4 : ℝ)⁻¹ • ∑ i, drift G I y (b i)) := by
  let H := fderiv ℝ (fderiv ℝ v) y - ((compL ℝ V V ℝ) (fderiv ℝ v y)).comp G
  have ht : ∑ i, realHessian G v y (e i) (e i) = ∑ i, realHessian G v y (b i) (b i) :=
    trace_bilinear H e b
  rw [← ht, ← drift_trace G hII e he b, Fintype.sum_sum_type]
  simp_rw [he, ← Finset.sum_add_distrib]
  exact trace_projection hG hII hv hI (fun i ↦ e (.inl i))

end Trace

end MAKH.Chart
