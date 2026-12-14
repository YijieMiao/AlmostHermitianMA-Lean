module

public import MAKH.Levi

@[expose] public section

/-!
# Change of coordinates for the Levi-Civita connection

All identifications of metrics are required only as germs. Neither the
transition map nor its inverse need be defined geometrically outside the charts.
-/

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped ContDiff

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set E} {x : E} {g h : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E}

/-- First variation of the pullback of a metric under a C² coordinate change. -/
theorem metric_pullback_deriv (hg : IsChartMetric U g) (hh : IsChartMetric V h)
    (hx : x ∈ U) (hy : F x ∈ V) (hF : ContDiffAt ℝ 2 F x)
    (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))
    (X Y Z : E) :
    let A := fderiv ℝ F x
    let B := fderiv ℝ (fderiv ℝ F) x
    fderiv ℝ g x X Y Z =
      fderiv ℝ h (F x) (A X) (A Y) (A Z) +
        h (F x) (B X Y) (A Z) + h (F x) (A Y) (B X Z) := by
  have dg := (hg.smoothAt hx).differentiableAt (by simp)
  have dh := (hh.smoothAt hy).differentiableAt (by simp)
  have dF := hF.differentiableAt (by simp)
  have ddF := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have dY := ddF.clm_apply (differentiableAt_const Y)
  have dZ := ddF.clm_apply (differentiableAt_const Z)
  have eq : (fun t ↦ g t Y Z) =ᶠ[𝓝 x]
      (fun t ↦ (h ∘ F) t (fderiv ℝ F t Y) (fderiv ℝ F t Z)) :=
    hp.mono (fun t ht ↦ ht Y Z)
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L X) (eq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply (dg.clm_apply (differentiableAt_const Y)) (differentiableAt_const Z),
    fderiv_clm_apply dg (differentiableAt_const Y),
    fderiv_clm_apply ((dh.comp x dF).clm_apply dY) dZ,
    fderiv_clm_apply (dh.comp x dF) dY,
    fderiv_clm_apply ddF (differentiableAt_const Y),
    fderiv_clm_apply ddF (differentiableAt_const Z), fderiv_comp x dh dF] at he
  simp at he
  dsimp
  rw [he]
  ring

variable [FiniteDimensional ℝ E]

/-- The Christoffel coefficients have the inhomogeneous second derivative
correction dictated by a change of chart. -/
theorem christoffel_transition (hg : IsChartMetric U g) (hh : IsChartMetric V h)
    (hx : x ∈ U) (hy : F x ∈ V) (hF : ContDiffAt ℝ 2 F x)
    (hs : Function.Surjective (fderiv ℝ F x))
    (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))
    (X Y : E) :
    fderiv ℝ F x (christoffel g x X Y) =
      christoffel h (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) +
        fderiv ℝ (fderiv ℝ F) x X Y := by
  apply (hh.invertible hy).injective
  apply ContinuousLinearMap.ext
  intro W
  obtain ⟨Z, rfl⟩ := hs W
  have hd := metric_pullback_deriv hg hh hx hy hF hp
  have symm : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  rw [← hp.self_of_nhds, map_add, add_apply, hg.koszul hx, hh.koszul hy,
    hd X Y Z, hd Y X Z, hd Z X Y, symm Y X, symm Z X, symm Z Y,
    hh.2.2.1 _ hy (fderiv ℝ F x Y) (fderiv ℝ (fderiv ℝ F) x X Z)]
  ring

variable {J K : E → E →L[ℝ] E} {u : E → ℝ}

/-- The inhomogeneous correction precisely cancels the non-tensorial term
from the second derivative chain rule for a real-valued function. -/
theorem realHessian_transition (hg : IsChartMetric U g) (hh : IsChartMetric V h)
    (hx : x ∈ U) (hy : F x ∈ V) (hF : ContDiffAt ℝ 2 F x)
    (hs : Function.Surjective (fderiv ℝ F x))
    (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))
    (hu : ContDiffAt ℝ 2 u (F x)) (X Y : E) :
    realHessian (christoffel g x) (u ∘ F) x X Y =
      realHessian (christoffel h (F x)) u (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) := by
  have dF := hF.differentiableAt (by simp)
  have du := hu.differentiableAt (by simp)
  have ddu := (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ddF := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have he : fderiv ℝ (u ∘ F) =ᶠ[𝓝 x]
      (fun t ↦ ((fderiv ℝ u ∘ F) t).comp (fderiv ℝ F t)) := by
    filter_upwards [hF.eventually (by simp),
      dF.continuousAt.tendsto.eventually (hu.eventually (by simp))] with t h₁ h₂
    exact fderiv_comp t (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  unfold realHessian
  rw [he.fderiv_eq, fderiv_clm_comp (ddu.comp x dF) ddF, fderiv_comp x ddu dF,
    fderiv_comp x du dF]
  simp [christoffel_transition hg hh hx hy hF hs hp]
  ring

/-- The covariant first derivative of an endomorphism transforms tensorially. -/
theorem covJ_transition (hg : IsChartMetric U g) (hh : IsChartMetric V h)
    (hx : x ∈ U) (hy : F x ∈ V) (hF : ContDiffAt ℝ 2 F x)
    (hs : Function.Surjective (fderiv ℝ F x))
    (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))
    (hJ : DifferentiableAt ℝ J x) (hK : DifferentiableAt ℝ K (F x))
    (hJK : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ F t (J t Y) = K (F t) (fderiv ℝ F t Y))
    (X Y : E) :
    fderiv ℝ F x (covJ (christoffel g x) J x X Y) =
      covJ (christoffel h (F x)) K (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) := by
  have dF := hF.differentiableAt (by simp)
  have ddF := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have eq : (fun t ↦ fderiv ℝ F t (J t Y)) =ᶠ[𝓝 x]
      (fun t ↦ (K ∘ F) t (fderiv ℝ F t Y)) := hJK.mono fun t ht ↦ ht Y
  have he := congrArg (fun L : E →L[ℝ] E ↦ L X) (eq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply ddF (hJ.clm_apply (differentiableAt_const Y)),
    fderiv_clm_apply (hK.comp x dF) (ddF.clm_apply (differentiableAt_const Y)),
    fderiv_clm_apply hJ (differentiableAt_const Y),
    fderiv_clm_apply ddF (differentiableAt_const Y), fderiv_comp x hK dF] at he
  simp at he
  unfold covJ
  rw [map_sub, map_add, hJK.self_of_nhds,
    christoffel_transition hg hh hx hy hF hs hp,
    christoffel_transition hg hh hx hy hF hs hp, hJK.self_of_nhds Y, map_add,
    add_comm (christoffel h _ _ _), ← add_assoc, he]
  abel

/-- Invariance of the vector-valued quadratic drift in MA §2.1. -/
theorem drift_transition (hg : IsChartMetric U g) (hh : IsChartMetric V h)
    (hx : x ∈ U) (hy : F x ∈ V) (hF : ContDiffAt ℝ 2 F x)
    (hs : Function.Surjective (fderiv ℝ F x))
    (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))
    (hJ : DifferentiableAt ℝ J x) (hK : DifferentiableAt ℝ K (F x))
    (hJK : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ F t (J t Y) = K (F t) (fderiv ℝ F t Y))
    (X : E) :
    fderiv ℝ F x (drift (christoffel g x) J x X) =
      drift (christoffel h (F x)) K (F x) (fderiv ℝ F x X) := by
  have hk := covJ_transition hg hh hx hy hF hs hp hJ hK hJK
  unfold drift
  rw [map_sub, hk, hk, hJK.self_of_nhds X]

section Forms

omit [FiniteDimensional ℝ E]

/-- A coordinate change intertwining the almost complex structures pulls back
the real two-form ddᶜu. No metric or surjectivity assumption is used. -/
theorem ddc_transition (hF : ContDiffAt ℝ 2 F x) (hu : ContDiffAt ℝ 2 u (F x))
    (hK : DifferentiableAt ℝ K (F x))
    (hJK : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ F t (J t Y) = K (F t) (fderiv ℝ F t Y))
    (X Y : E) :
    ddc J (u ∘ F) x X Y = ddc K u (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) := by
  have dF := hF.differentiableAt (by simp)
  have ddF := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have ddc₁ : DifferentiableAt ℝ (dc K u) (F x) :=
    (((hu.fderiv_right (m := 1) le_rfl).differentiableAt_one).clm_comp hK).neg
  have he : dc J (u ∘ F) =ᶠ[𝓝 x]
      (fun t ↦ ((dc K u ∘ F) t).comp (fderiv ℝ F t)) := by
    filter_upwards [hJK, hF.eventually (by simp),
      dF.continuousAt.tendsto.eventually (hu.eventually (by simp))] with t h₀ h₁ h₂
    apply ContinuousLinearMap.ext
    intro Z
    simp [dc, fderiv_comp t (h₂.differentiableAt (by simp))
      (h₁.differentiableAt (by simp)), h₀]
  unfold ddc
  rw [he.fderiv_eq, fderiv_clm_comp (ddc₁.comp x dF) ddF, fderiv_comp x ddc₁ dF]
  have symm : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  simp [symm X Y]

/-- Naturality for the full real (1,1)-form, including the paper's factor 1/2. -/
theorem complexHessian_transition (hF : ContDiffAt ℝ 2 F x) (hu : ContDiffAt ℝ 2 u (F x))
    (hK : DifferentiableAt ℝ K (F x))
    (hJK : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ F t (J t Y) = K (F t) (fderiv ℝ F t Y))
    (X Y : E) :
    complexHessian J (u ∘ F) x X Y =
      complexHessian K u (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) := by
  unfold complexHessian type11
  rw [ddc_transition hF hu hK hJK, ddc_transition hF hu hK hJK,
    hJK.self_of_nhds X, hJK.self_of_nhds Y]

end Forms

end MAKH.Chart
