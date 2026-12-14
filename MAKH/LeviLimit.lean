module

public import MAKH.IntrinsicNormalization
public import MAKH.Levi
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# The C² limit in MA §4.3

The index is that of the already extracted subsequence. The input convergence
uses actual first and second Fréchet derivatives of the functions. Pointwise
convergence of these two derivatives suffices for the algebraic limit and the
exact Hölder exponent. The existence of such a subsequence is a separate step.
-/

noncomputable section
open Filter Topology

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℕ → E → ℝ} {v : E → ℝ} {x : E} {J : E → E →L[ℝ] E}

/-- Convergence of the two nonconstant terms in D(dᶜu). -/
theorem dc_deriv_limit (hu : ∀ i, ContDiffAt ℝ 2 (u i) x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x)
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ v x)))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x))) (X Y : E) :
    Tendsto (fun i ↦ fderiv ℝ (dc J (u i)) x X Y) atTop (𝓝 (fderiv ℝ (dc J v) x X Y)) := by
  have he (w : E → ℝ) (hw : ContDiffAt ℝ 2 w x) :
      fderiv ℝ (dc J w) x X Y =
        -fderiv ℝ (fderiv ℝ w) x X (J x Y) - fderiv ℝ w x (fderiv ℝ J x X Y) := by
    simpa [realHessian, covJ] using covariant_dc 0 hw hJ X Y
  simp_rw [fun i ↦ he (u i) (hu i), he v hv]
  exact ((h₂.eval_const X).eval_const (J x Y)).neg.sub (h₁.eval_const _)

/-- Limit of the full projected real (1,1)-form, with the first-order J term. -/
theorem complexHessian_limit (hu : ∀ i, ContDiffAt ℝ 2 (u i) x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x)
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ v x)))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x))) (X Y : E) :
    Tendsto (fun i ↦ complexHessian J (u i) x X Y) atTop (𝓝 (complexHessian J v x X Y)) := by
  have h := dc_deriv_limit hu hv hJ h₁ h₂
  have hd (U V : E) :
      Tendsto (fun i ↦ ddc J (u i) x U V) atTop (𝓝 (ddc J v x U V)) :=
    (h U V).sub (h V U)
  exact (((hd X Y).add (hd (J x X) (J x Y))).div_const 2).div_const 2

/-- The exact second derivative Hölder quotient in one fixed coordinate chart. -/
def secondHolderQuotient (α : ℝ) (v : E → ℝ) (x y : E) : ℝ :=
  ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ / ‖x - y‖ ^ α

/-- Hölder seminorm over distinct pairs. In the unbounded case the real
supremum convention is used. We prove boundedness before taking it. -/
def secondHolderSeminorm (α : ℝ) (v : E → ℝ) (U : Set E) : ℝ :=
  sSup {r | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ secondHolderQuotient α v x y = r}

private theorem norm_sub_limit {W : Type*} [NormedAddCommGroup W]
    {f g : ℕ → W} {a b : W} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun i ↦ ‖f i - g i‖) atTop (𝓝 ‖a - b‖) :=
  (hf.sub hg).norm

theorem secondHolderQuotient_limit {U : Set E} (α : ℝ)
    (h₂ : ∀ z ∈ U, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) z) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) z))) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Tendsto (fun i ↦ secondHolderQuotient α (u i) x y) atTop
      (𝓝 (secondHolderQuotient α v x y)) :=
  (norm_sub_limit (W := E →L[ℝ] E →L[ℝ] ℝ) (h₂ x hx) (h₂ y hy)).div_const (‖x - y‖ ^ α)

/-- The same exponent and the same constant survive. Both the pointwise bound
and its supremum are returned, including for empty and singleton domains. -/
theorem secondHolder_limit {U : Set E} {α C : ℝ} (hC : 0 ≤ C)
    (h₂ : ∀ z ∈ U, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) z) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) z)))
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → secondHolderQuotient α (u i) x y ≤ C) :
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → secondHolderQuotient α v x y ≤ C) ∧
      secondHolderSeminorm α v U ≤ C := by
  have he (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) (hne : x ≠ y) :
      secondHolderQuotient α v x y ≤ C :=
    le_of_tendsto (secondHolderQuotient_limit α h₂ hx hy)
      (Eventually.of_forall fun i ↦ h i x hx y hy hne)
  refine ⟨he, Real.sSup_le ?_ hC⟩
  rintro _ ⟨x, hx, y, hy, hne, rfl⟩
  exact he x hx y hy hne

/-- The equicontinuity estimate of §4.3 also passes to a limit for a general
modulus. The right-hand side may include chart-dependent distortions. -/
theorem secondModulus_limit {U : Set E} (Ω : ℝ → ℝ)
    (h₂ : ∀ z ∈ U, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) z) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) z)))
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (u i)) x -
      fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ Ω ‖x - y‖) (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ Ω ‖x - y‖ :=
  le_of_tendsto (norm_sub_limit (W := E →L[ℝ] E →L[ℝ] ℝ) (h₂ x hx) (h₂ y hy))
    (Eventually.of_forall fun i ↦ h i x hx y hy)

/-- Two applications of the theorem on locally uniform convergence of
derivatives identify both independent jet limits with actual derivatives.
C² regularity of v is a conclusion. -/
theorem identify_jet_limits {U : Set E} (ho : IsOpen U)
    (hu : ∀ i, ContDiffOn ℝ 2 (u i) U)
    (h₀ : ∀ x ∈ U, Tendsto (fun i ↦ u i x) atTop (𝓝 (v x)))
    {p : E → E →L[ℝ] ℝ} {q : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h₁ : TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (u i)) p atTop U)
    (h₂ : TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u i))) q atTop U) :
    ContDiffOn ℝ 2 v U ∧ Set.EqOn (fderiv ℝ v) p U ∧
      Set.EqOn (fderiv ℝ (fderiv ℝ v)) q U := by
  have hdu (i : ℕ) (x : E) (hx : x ∈ U) := ho.contDiffOn_iff.mp (hu i) hx
  have hdu' (i : ℕ) (x : E) (hx : x ∈ U) :=
    (hdu i x hx).fderiv_right (m := 1) le_rfl
  have h₁' (x : E) (hx : x ∈ U) : HasFDerivAt v (p x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho h₁
      (fun i z hz ↦ ((hdu i z hz).differentiableAt (by simp)).hasFDerivAt) h₀ hx
  have h₂' (x : E) (hx : x ∈ U) : HasFDerivAt (fderiv ℝ v) (q x) x := by
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn ho h₂
      (fun i z hz ↦ (hdu' i z hz).differentiableAt_one.hasFDerivAt) ?_ hx
    intro z hz
    rw [(h₁' z hz).fderiv]
    exact h₁.tendsto_at hz
  have eq₂ : Set.EqOn (fderiv ℝ (fderiv ℝ v)) q U := fun _ hz ↦ (h₂' _ hz).fderiv
  have hq : ContinuousOn q U := by
    apply h₂.continuousOn
    apply Eventually.frequently
    refine Eventually.of_forall fun i z hz ↦ ?_
    exact ((hdu' i z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨?_, fun _ hz ↦ (h₁' _ hz).fderiv, eq₂⟩
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) ho).mpr
    ⟨fun z hz ↦ (h₁' z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
    ⟨fun z hz ↦ (h₂' z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr (hq.congr eq₂)

end MAKH.Chart
