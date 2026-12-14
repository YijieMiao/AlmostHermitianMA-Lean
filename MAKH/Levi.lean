module

public import MAKH.Projection
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Levi-Civita coefficients on a real coordinate domain

The model norm is fixed. The metric varies on an arbitrary open subset of a
finite-dimensional real normed space. Its inverse is obtained by proving
invertibility from positivity. No choice of orthonormal coordinates is needed.
-/

noncomputable section
open ContinuousLinearMap Filter Topology
open scoped ContDiff

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- A smooth positive symmetric real metric on a coordinate domain. -/
def IsChartMetric (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
    (∀ x ∈ U, ∀ X Y, g x X Y = g x Y X) ∧
    (∀ x ∈ U, ∀ X, X ≠ 0 → 0 < g x X X)

-- Specialize the standard operator norm instances to three nested maps.
local instance triNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)

local instance triSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The lowered Christoffel symbols, constructed from the first derivative of g. -/
def lowerChristoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let d := fderiv ℝ g x
  let e : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := d.flip
  let f : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp e
  (2 : ℝ)⁻¹ • (d + e - f)

/-- Raising the last covariant index. The inverse only has geometric meaning
where the metric is nondegenerate. -/
def christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (compL ℝ E (E →L[ℝ] ℝ) E (g x).inverse).comp (lowerChristoffel g x)

theorem lowerChristoffel_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y Z : E) :
    lowerChristoffel g x X Y Z =
      (fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y) / 2 := by
  change (2 : ℝ)⁻¹ *
    (fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y) = _
  ring

theorem IsChartMetric.smoothAt (hg : IsChartMetric U g) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ g x :=
  hg.1.contDiffOn_iff.mp hg.2.1 hx

/-- Differentiation preserves symmetry even though the metric may have
arbitrary values outside the coordinate domain. -/
theorem IsChartMetric.deriv_symm (hg : IsChartMetric U g) (hx : x ∈ U) (X Y Z : E) :
    fderiv ℝ g x X Y Z = fderiv ℝ g x X Z Y := by
  have hd := (hg.smoothAt hx).differentiableAt (by simp)
  have eq : (fun t ↦ g t Y Z) =ᶠ[𝓝 x] (fun t ↦ g t Z Y) :=
    Filter.Eventually.mono (hg.1.eventually_mem hx) (fun t ht ↦ hg.2.2.1 t ht Y Z)
  have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L X) (eq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const Y)) (differentiableAt_const Z),
    fderiv_clm_apply (hd.clm_apply (differentiableAt_const Z)) (differentiableAt_const Y),
    fderiv_clm_apply hd (differentiableAt_const Y),
    fderiv_clm_apply hd (differentiableAt_const Z)] at h
  simpa using h

variable [FiniteDimensional ℝ E]

theorem IsChartMetric.invertible (hg : IsChartMetric U g) (hx : x ∈ U) :
    (g x).IsInvertible := by
  have hi : Function.Injective (g x).toLinearMap := by
    intro X Y h
    have h0 : g x (X - Y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    by_contra hne
    have hpos := hg.2.2.2 x hx _ (sub_ne_zero.mpr hne)
    rw [h0, zero_apply] at hpos
    exact lt_irrefl _ hpos
  have he : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨(LinearEquiv.ofBijective (g x).toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- Koszul formula on constant coordinate fields. -/
theorem IsChartMetric.koszul (hg : IsChartMetric U g) (hx : x ∈ U) (X Y Z : E) :
    g x (christoffel g x X Y) Z =
      (fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y) / 2 := by
  have he : lowerChristoffel g x X Y = g x (christoffel g x X Y) :=
    (hg.invertible hx).inverse_apply_eq.mp rfl
  rw [← he, lowerChristoffel_apply]

/-- Vanishing of the coordinate torsion. -/
theorem IsChartMetric.christoffel_symm (hg : IsChartMetric U g) (hx : x ∈ U) (X Y : E) :
    christoffel g x X Y = christoffel g x Y X := by
  apply (hg.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro Z
  rw [hg.koszul hx, hg.koszul hx, hg.deriv_symm hx Z X Y, add_comm]

/-- Metric compatibility on constant coordinate fields. -/
theorem IsChartMetric.compatible (hg : IsChartMetric U g) (hx : x ∈ U) (X Y Z : E) :
    fderiv ℝ g x X Y Z =
      g x (christoffel g x X Y) Z + g x Y (christoffel g x X Z) := by
  rw [hg.2.2.1 x hx Y, hg.koszul hx, hg.koszul hx,
    hg.deriv_symm hx X Z Y, hg.deriv_symm hx Z X Y, hg.deriv_symm hx Y X Z]
  ring

/-- Pointwise uniqueness among all torsion-free metric Christoffel tensors. -/
theorem IsChartMetric.unique (hg : IsChartMetric U g) (hx : x ∈ U)
    {Γ : E →L[ℝ] E →L[ℝ] E} (ht : ∀ X Y, Γ X Y = Γ Y X)
    (hm : ∀ X Y Z, fderiv ℝ g x X Y Z = g x (Γ X Y) Z + g x Y (Γ X Z)) :
    Γ = christoffel g x := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  apply (hg.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro Z
  rw [hg.koszul hx, hm, hm, hm, ht Y X, ht Z X, ht Z Y,
    hg.2.2.1 x hx Y, hg.2.2.1 x hx X]
  ring

omit [FiniteDimensional ℝ E] in
private theorem smooth_raise {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : E → F →L[ℝ] G} {b : E → E →L[ℝ] E →L[ℝ] F}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun t ↦ (compL ℝ E F G (a t)).comp (b t)) x := by
  exact ((compL ℝ E F G).contDiff.contDiffAt.comp x ha).clm_comp hb

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 600000 in
/-- The Levi-Civita coefficients are smooth on the whole coordinate domain. -/
theorem IsChartMetric.christoffel_smooth (hg : IsChartMetric U g) :
    ContDiffOn ℝ ∞ (christoffel g) U := by
  let := FiniteDimensional.completeSpace ℝ E
  rw [hg.1.contDiffOn_iff]
  intro x hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) x := (hg.smoothAt hx).fderiv_right (m := ∞) (by simp)
  have hi : ContDiffAt ℝ ∞ (fun t ↦ (g t).inverse) x :=
    ((hg.invertible hx).contDiffAt_map_inverse (n := ∞)).comp x (hg.smoothAt hx)
  have hf : ContDiffAt ℝ ∞ (fun t ↦ (fderiv ℝ g t).flip) x :=
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x hd
  let F := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hl : ContDiffAt ℝ ∞ (lowerChristoffel g) x :=
    ContDiffAt.const_smul (2 : ℝ)⁻¹
      ((hd.add hf).sub (((compL ℝ E _ _) F).contDiff.contDiffAt.comp x hf))
  exact smooth_raise (F := E →L[ℝ] ℝ) (G := E) hi hl

/-- The action on vector fields. -/
def nabla (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + christoffel g x (X x) (Y x)

variable {X Y Z : E → E} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem nabla_add_left (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X Y Z : E → E) (x : E) :
    nabla g (X + Y) Z x = nabla g X Z x + nabla g Y Z x := by
  simp [nabla]
  abel

omit [FiniteDimensional ℝ E] in
theorem nabla_smul_left (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (X Y : E → E) (x : E) :
    nabla g (f • X) Y x = f x • nabla g X Y x := by
  simp [nabla, smul_add]

omit [FiniteDimensional ℝ E] in
theorem nabla_add_right (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X : E → E)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    nabla g X (Y + Z) x = nabla g X Y x + nabla g X Z x := by
  simp [nabla, fderiv_add hY hZ]
  abel

omit [FiniteDimensional ℝ E] in
theorem nabla_smul_right (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X : E → E)
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    nabla g X (f • Y) x = f x • nabla g X Y x + (fderiv ℝ f x (X x)) • Y x := by
  simp [nabla, fderiv_smul hf hY, smul_add]
  abel

theorem IsChartMetric.torsion_free (hg : IsChartMetric U g) (hx : x ∈ U) (X Y : E → E) :
    nabla g X Y x - nabla g Y X x = VectorField.lieBracket ℝ X Y x := by
  unfold nabla VectorField.lieBracket
  rw [hg.christoffel_symm hx (Y x) (X x), add_sub_add_right_eq_sub]

theorem IsChartMetric.metric_compatible (hg : IsChartMetric U g) (hx : x ∈ U) (X : E → E)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun t ↦ g t (Y t) (Z t)) x (X x) =
      g x (nabla g X Y x) (Z x) + g x (Y x) (nabla g X Z x) := by
  have hd := (hg.smoothAt hx).differentiableAt (by simp)
  rw [fderiv_clm_apply (hd.clm_apply hY) hZ, fderiv_clm_apply hd hY]
  simp [nabla, hg.compatible hx]
  ring

section Projection

omit [FiniteDimensional ℝ E]

/-- Agreement with the real Hessian of the projection formula, for an arbitrary
differentiable extension Y of the second vector. -/
theorem nabla_hessian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X : E → E)
    (hf : ContDiffAt ℝ 2 f x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (fun t ↦ fderiv ℝ f t (Y t)) x (X x) - fderiv ℝ f x (nabla g X Y x) =
      realHessian (christoffel g x) f x (X x) (Y x) := by
  rw [fderiv_clm_apply (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one hY]
  simp [realHessian, nabla]

variable {J : E → E →L[ℝ] E} {ωg : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The covariant derivative of J in the projection formula uses this connection. -/
theorem nabla_endomorphism (g : E → E →L[ℝ] E →L[ℝ] ℝ) (X : E → E)
    (hJ : DifferentiableAt ℝ J x) (hY : DifferentiableAt ℝ Y x) :
    nabla g X (fun t ↦ J t (Y t)) x - J x (nabla g X Y x) =
      covJ (christoffel g x) J x (X x) (Y x) := by
  simp [covJ, nabla, fderiv_clm_apply hJ hY]
  abel

/-- Metric of the paper, g(X,Y) = ωg(X,JY). -/
def metricOfForm (ωg : E → E →L[ℝ] E →L[ℝ] ℝ) (J : E → E →L[ℝ] E) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip (J x)).comp (ωg x)

theorem metricOfForm_apply (ωg : E → E →L[ℝ] E →L[ℝ] ℝ) (J : E → E →L[ℝ] E)
    (x X Y : E) : metricOfForm ωg J x X Y = ωg x X (J x Y) := rfl

/-- The hypotheses here only concern the almost complex structure and the
positive real (1,1)-form, not the connection. -/
theorem metricOfForm_isChartMetric (ho : IsOpen U) (hωg : ContDiffOn ℝ ∞ ωg U)
    (hJ : ContDiffOn ℝ ∞ J U) (hJJ : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (halt : ∀ x ∈ U, ∀ X Y, ωg x X Y = -ωg x Y X)
    (h11 : ∀ x ∈ U, ∀ X Y, ωg x (J x X) (J x Y) = ωg x X Y)
    (hpos : ∀ x ∈ U, ∀ X, X ≠ 0 → 0 < ωg x X (J x X)) :
    IsChartMetric U (metricOfForm ωg J) := by
  refine ⟨ho, ?_, ?_, hpos⟩
  · exact ((compL ℝ E E ℝ).flip.contDiff.comp_contDiffOn hJ).clm_comp hωg
  intro x hx X Y
  rw [metricOfForm_apply, metricOfForm_apply, ← h11 x hx X (J x Y),
    hJJ x hx Y, map_neg, halt x hx (J x X) Y, neg_neg]

end Projection

/-- MA §2.1 with the Levi-Civita connection constructed directly from ωg and J. -/
theorem almostHermitian_real_projection {J : E → E →L[ℝ] E}
    {ωg : E → E →L[ℝ] E →L[ℝ] ℝ}
    (ho : IsOpen U) (hωg : ContDiffOn ℝ ∞ ωg U)
    (hJ : ContDiffOn ℝ ∞ J U) (hJJ : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (halt : ∀ x ∈ U, ∀ X Y, ωg x X Y = -ωg x Y X)
    (h11 : ∀ x ∈ U, ∀ X Y, ωg x (J x X) (J x Y) = ωg x X Y)
    (hpos : ∀ x ∈ U, ∀ X, X ≠ 0 → 0 < ωg x X (J x X))
    (hx : x ∈ U) (hf : ContDiffAt ℝ 2 f x) (X : E) :
    let g := metricOfForm ωg J
    let Γ := christoffel g x
    2 * (ωg x X (J x X) + complexHessian J f x X (J x X)) =
      2 * g x X X + realHessian Γ f x X X + realHessian Γ f x (J x X) (J x X) +
        fderiv ℝ f x (drift Γ J x X) := by
  have hg := metricOfForm_isChartMetric ho hωg hJ hJJ halt h11 hpos
  exact real_projection (hg.christoffel_symm hx) (hJJ x hx) hf
    ((ho.contDiffOn_iff.mp hJ hx).differentiableAt (by simp)) (fun A B ↦ ωg x A B) X

end MAKH.Chart
