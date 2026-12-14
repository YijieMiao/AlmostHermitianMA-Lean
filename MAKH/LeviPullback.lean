module

public import MAKH.LeviCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# Canonical metric in a chart of a smooth Riemannian manifold
-/

noncomputable section
open Bundle Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff

namespace MAKH.Riemannian

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Differential of the inverse chart, identifying coordinate and tangent vectors. -/
def chartTangent (x : M) (y : E) :
    E →L[ℝ] TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x).symm y) :=
  mfderiv% (extChartAt 𝓘(ℝ, E) x).symm y

/-- The pullback of the given bundle metric by the inverse chart. -/
def chartMetric (x : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E _ ℝ).flip (chartTangent x y)).comp
    ((innerSL ℝ).comp (chartTangent x y))

omit [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartMetric_apply (x : M) (y X Y : E) :
    chartMetric x y X Y = inner ℝ (chartTangent x y X) (chartTangent x y Y) := rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartTangent_invertible (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    (chartTangent x y).IsInvertible := by
  have hi := isInvertible_mfderivWithin_extChartAt_symm hy
  rw [mfderivWithin_of_mem_nhds (by simp [mfld_simps])] at hi
  exact hi

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartTangent_vectorCoordinates (x : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (X : Π t : M, TangentSpace 𝓘(ℝ, E) t) :
    chartTangent x y (vectorCoordinates x X y) = X ((extChartAt 𝓘(ℝ, E) x).symm y) := by
  apply Eq.symm
  apply (chartTangent_invertible x hy).inverse_apply_eq.mp
  unfold vectorCoordinates
  rw [VectorField.mpullbackWithin_apply, mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
  rfl

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartMetric_represents (x : M) : RepresentsMetric (E := E) x (chartMetric x) := by
  intro X Y
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy
  rw [chartMetric_apply, chartTangent_vectorCoordinates x hy X, chartTangent_vectorCoordinates x hy Y]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem chartTangent_smooth (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (X : E) :
    CMDiffAt ∞ (fun z ↦ (TotalSpace.mk' E ((extChartAt 𝓘(ℝ, E) x).symm z) (chartTangent x z X) : TangentBundle 𝓘(ℝ, E) M)) y := by
  let V : Π t : E, TangentSpace 𝓘(ℝ, E) t := fun _ ↦ X
  have hv : CMDiffAt ∞ (T% V) y :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (c := X))
  have he := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) x hy).contMDiffAt
    (by simp [mfld_simps])
  have ht := he.contMDiffAt_tangentMap (X := (V y : TangentBundle 𝓘(ℝ, E) E))
    (m := ∞) (by simp)
  exact ht.comp y hv

variable [FiniteDimensional ℝ E]

/-- The coordinate metric is smooth and positive on the entire chart image. -/
theorem chartMetric_isChartMetric (x : M) :
    Chart.IsChartMetric (extChartAt 𝓘(ℝ, E) x).target (chartMetric x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mfld_simps] using (chartAt E x).open_target
  · apply contDiffOn_clm_apply.mpr
    intro X
    apply contDiffOn_clm_apply.mpr
    intro Y y hy
    have hd := ContMDiffAt.inner_bundle (b := (extChartAt 𝓘(ℝ, E) x).symm)
      (v := fun t ↦ chartTangent x t X) (w := fun t ↦ chartTangent x t Y)
      (chartTangent_smooth x hy X) (chartTangent_smooth x hy Y)
    exact hd.contDiffAt.contDiffWithinAt
  · intro y _ X Y
    rw [chartMetric_apply, chartMetric_apply, real_inner_comm]
  · intro y hy X hX
    rw [chartMetric_apply]
    exact real_inner_self_pos.mpr (fun he ↦ hX <|
      (chartTangent_invertible x hy).injective (he.trans (map_zero _).symm))

variable {x : M} {u : M → ℝ} {X Y : Π p : M, TangentSpace 𝓘(ℝ, E) p}

/-- The canonical metric in the chart produces exactly the intrinsic connection. -/
theorem leviCivita_chartMetric (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x) : E) =
      Chart.nabla (chartMetric x) (vectorCoordinates x X) (vectorCoordinates x Y)
        (extChartAt 𝓘(ℝ, E) x x) :=
  leviCivita_in_coordinates (chartMetric_isChartMetric x) (mem_extChartAt_target x)
    (chartMetric_represents x) hX hY

/-- Intrinsic and coordinate Hessians agree with no metric-identification hypothesis. -/
theorem leviHessian_chartMetric (hu : CMDiffAt 2 u x)
    (hX : MDiffAt (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    leviHessian u X Y x =
      Chart.realHessian (Chart.christoffel (chartMetric x) (extChartAt 𝓘(ℝ, E) x x))
        (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) (X x) (Y x) :=
  leviHessian_in_coordinates (chartMetric_isChartMetric x) (mem_extChartAt_target x)
    (chartMetric_represents x) hu hX hY

/-- For C² functions the intrinsic Hessian is symmetric at every point. -/
theorem leviHessian_symm (hu : CMDiffAt 2 u x)
    (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    leviHessian u X Y x = leviHessian u Y X x := by
  have hg := chartMetric_isChartMetric (E := E) x
  have hs := (scalar_contDiff_coordinates hu).isSymmSndFDerivAt (by simp)
  rw [leviHessian_chartMetric hu (hX.mdifferentiableAt one_ne_zero) hY,
    leviHessian_chartMetric hu (hY.mdifferentiableAt one_ne_zero) hX]
  unfold Chart.realHessian
  rw [hs (X x) (Y x), hg.christoffel_symm (mem_extChartAt_target x) (X x) (Y x)]

end MAKH.Riemannian
