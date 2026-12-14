module

public import MAKH.Levi
public import MAKH.LeviManifold

@[expose] public section

/-!
# Identifying Mathlib's intrinsic connection in a manifold chart

A local metric is specified by its values on coordinate representatives of
vector fields. Equality of the connections is deduced from this order-zero
metric identification and Koszul's formula.
-/

noncomputable section

open Bundle Filter Topology VectorField FiberBundle
open scoped Manifold ContDiff

namespace MAKH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Chart.IsChartMetric.koszul_fields {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} {x : E} {X Y Z : E → E}
    (hg : Chart.IsChartMetric U g) (hx : x ∈ U) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    g x (Chart.nabla g X Y x) (Z x) =
      (fderiv ℝ (fun t ↦ g t (Y t) (Z t)) x (X x) +
       fderiv ℝ (fun t ↦ g t (Z t) (X t)) x (Y x) -
       fderiv ℝ (fun t ↦ g t (X t) (Y t)) x (Z x) -
       g x (Y x) (lieBracket ℝ X Z x) - g x (Z x) (lieBracket ℝ Y X x) +
       g x (X x) (lieBracket ℝ Z Y x)) / 2 := by
  rw [hg.metric_compatible hx X hY hZ, hg.metric_compatible hx Y hZ hX,
    hg.metric_compatible hx Z hX hY, ← hg.torsion_free hx X Z, ← hg.torsion_free hx Y X,
    ← hg.torsion_free hx Z Y, map_sub, map_sub, map_sub,
    hg.2.2.1 _ hx (Chart.nabla g Y Z x), hg.2.2.1 _ hx (Chart.nabla g Z X x),
    hg.2.2.1 _ hx (Chart.nabla g X Y x)]
  ring

namespace Riemannian

set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ E] in
/-- Pull a vector field back by the inverse of the chart centred at x. -/
def vectorCoordinates (x : M) (X : Π t : M, TangentSpace 𝓘(ℝ, E) t) (y : E) : E :=
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm X (Set.range 𝓘(ℝ, E)) y

variable [IsManifold 𝓘(ℝ, E) 2 M]
variable {x : M} {X Y Z : Π t : M, TangentSpace 𝓘(ℝ, E) t}

omit [FiniteDimensional ℝ E] in
theorem vectorCoordinates_self (x : M) (X : Π t : M, TangentSpace 𝓘(ℝ, E) t) :
    vectorCoordinates x X (extChartAt 𝓘(ℝ, E) x x) = (X x : E) := by
  unfold vectorCoordinates
  erw [mpullbackWithin_apply, mfderivWithin_range_extChartAt_symm,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply, extChartAt_to_inv]

omit [FiniteDimensional ℝ E] in
theorem bracket_coordinates (x : M) (X Y : Π t : M, TangentSpace 𝓘(ℝ, E) t) :
    (mlieBracket 𝓘(ℝ, E) X Y x : E) =
      lieBracket ℝ (vectorCoordinates x X) (vectorCoordinates x Y) (extChartAt 𝓘(ℝ, E) x x) := by
  erw [← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
  unfold vectorCoordinates
  simp [mfld_simps]


theorem vectorCoordinates_differentiable (hX : MDiffAt (T% X) x) :
    DifferentiableAt ℝ (vectorCoordinates x X) (extChartAt 𝓘(ℝ, E) x x) := by
  let := FiniteDimensional.completeSpace ℝ E
  have h := (hX.mdifferentiableWithinAt (s := Set.univ)).differentiableWithinAt_mpullbackWithin_vectorField
  unfold vectorCoordinates
  simpa [mfld_simps, differentiableWithinAt_univ] using h

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Equality of a chart metric with the given bundle metric near x, tested
on every pair of vector fields. No connection or derivative of a metric occurs. -/
def RepresentsMetric (x : M) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ X Y : Π t : M, TangentSpace 𝓘(ℝ, E) t,
    (fun y ↦ g y (vectorCoordinates x X y) (vectorCoordinates x Y y)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      (fun y ↦ inner ℝ (X ((extChartAt 𝓘(ℝ, E) x).symm y)) (Y ((extChartAt 𝓘(ℝ, E) x).symm y)))

omit [FiniteDimensional ℝ E] in
theorem RepresentsMetric.inner_deriv (hm : RepresentsMetric x g)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (V : TangentSpace 𝓘(ℝ, E) x) :
    (d% (fun t ↦ inner ℝ (Y t) (Z t)) x) V =
      fderiv ℝ (fun y ↦ g y (vectorCoordinates x Y y) (vectorCoordinates x Z y))
        (extChartAt 𝓘(ℝ, E) x x) V := by
  have hd : MDiffAt (fun t ↦ inner ℝ (Y t) (Z t)) x :=
    MDifferentiableAt.inner_bundle (b := fun t : M ↦ t) (v := Y) (w := Z) hY hZ
  rw [(hm Y Z).fderiv_eq, hd.mvfderiv]
  simp [mfld_simps]
  rfl

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem RepresentsMetric.inner_self (hm : RepresentsMetric x g) (Y Z : Π t : M, TangentSpace 𝓘(ℝ, E) t) :
    g (extChartAt 𝓘(ℝ, E) x x) (Y x) (Z x) = inner ℝ (Y x) (Z x) := by
  have he := (hm Y Z).self_of_nhds
  dsimp only at he
  rw [vectorCoordinates_self, vectorCoordinates_self, extChartAt_to_inv] at he
  exact he

/-- The vector of intrinsic covariant derivatives is the coordinate expression
DY(X) + Γ(X,Y) in the chart centred at the evaluation point. -/
theorem leviCivita_in_coordinates (hg : Chart.IsChartMetric U g)
    (hx : extChartAt 𝓘(ℝ, E) x x ∈ U) (hm : RepresentsMetric x g)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x) : E) =
      Chart.nabla g (vectorCoordinates x X) (vectorCoordinates x Y) (extChartAt 𝓘(ℝ, E) x x) := by
  apply (hg.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro W
  let Z := FiberBundle.extend (E := (TangentSpace 𝓘(ℝ, E) : M → Type _)) E
    (show TangentSpace 𝓘(ℝ, E) x from W)
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend _ _ _
  have hW : (Z x : E) = W := extend_apply_self _ _
  have ha := CovariantDerivative.leviCivitaConnection_apply_inner 𝓘(ℝ, E) hX hY hZ
  have hb := hg.koszul_fields hx (vectorCoordinates_differentiable hX)
    (vectorCoordinates_differentiable hY) (vectorCoordinates_differentiable hZ)
  rw [vectorCoordinates_self, vectorCoordinates_self, vectorCoordinates_self,
    ← hm.inner_deriv hY hZ, ← hm.inner_deriv hZ hX, ← hm.inner_deriv hX hY,
    ← bracket_coordinates x X Z, ← bracket_coordinates x Y X, ← bracket_coordinates x Z Y,
    hm.inner_self Y _, hm.inner_self Z _, hm.inner_self X _] at hb
  rw [← hW, hb, ← ha]
  exact hm.inner_self (fun t ↦ CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y t (X t)) Z

variable {u : M → ℝ}

section ScalarFunctions

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [IsManifold 𝓘(ℝ, E) 2 M] in
/-- Ordinary directional derivatives are the intrinsic first derivatives
in the coordinates centred at the point in question. -/
theorem scalar_derivative_coordinates (hu : MDiffAt u x) (V : TangentSpace 𝓘(ℝ, E) x) :
    (d% u x) V =
      fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) V := by
  rw [hu.mvfderiv]
  simp [mfld_simps]
  rfl

theorem scalar_contDiff_coordinates (hu : CMDiffAt 2 u x) :
    ContDiffAt ℝ 2 (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have he := (contMDiffWithinAt_extChartAt_symm_range (I := 𝓘(ℝ, E)) (n := 2) x
    (mem_extChartAt_target x)).contMDiffAt (by simp [mfld_simps])
  exact (hu.comp_of_eq he (extChartAt_to_inv x)).contDiffAt

/-- A scalar differential applied to a vector field, on the whole chart germ. -/
theorem scalar_field_coordinates (hu : CMDiffAt 2 u x) (Y : Π t : M, TangentSpace 𝓘(ℝ, E) t) :
    ((fun t ↦ (d% u t) (Y t)) ∘ (extChartAt 𝓘(ℝ, E) x).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      (fun y ↦ fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) y (vectorCoordinates x Y y)) := by
  have hh : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (extChartAt 𝓘(ℝ, E) x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).tendsto
  have he := hh.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hu)
  filter_upwards [he, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x] with y h₁ h₂
  have hc := mvfderiv_comp_mfderivWithin y (h₁.mdifferentiableAt (by simp))
    (mdifferentiableWithinAt_extChartAt_symm h₂)
    (𝓘(ℝ, E).uniqueMDiffOn y (by simp [mfld_simps]))
  have hi := isInvertible_mfderivWithin_extChartAt_symm h₂
  have hp := congrArg (fun L : TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ ↦ L (vectorCoordinates (E := E) x Y y)) hc
  rw [ContinuousLinearMap.comp_apply, show (mfderiv[Set.range 𝓘(ℝ, E)]
      (extChartAt 𝓘(ℝ, E) x).symm y) (vectorCoordinates (E := E) x Y y) =
      Y ((extChartAt 𝓘(ℝ, E) x).symm y) from (hi.inverse_apply_eq.mp rfl).symm] at hp
  simpa [mfld_simps] using! hp.symm

end ScalarFunctions

/-- The intrinsic Hessian evaluated on vector fields. -/
def leviHessian (u : M → ℝ) (X Y : Π t : M, TangentSpace 𝓘(ℝ, E) t) (x : M) : ℝ :=
  (d% (fun t ↦ (d% u t) (Y t)) x) (X x) -
    (d% u x) (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M Y x (X x))

/-- The coordinate Hessian used by MAKH.Chart represents the intrinsic Hessian.
Dependence on derivatives of the extensions X and Y cancels. -/
theorem leviHessian_in_coordinates (hg : Chart.IsChartMetric U g)
    (hx : extChartAt 𝓘(ℝ, E) x x ∈ U) (hm : RepresentsMetric x g)
    (hu : CMDiffAt 2 u x) (hX : MDiffAt (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    leviHessian u X Y x = Chart.realHessian (Chart.christoffel g (extChartAt 𝓘(ℝ, E) x x))
      (u ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) (X x) (Y x) := by
  have hd := hY.mdifferentiableAt one_ne_zero
  have hf := (hu.mvfderiv hY le_rfl).mdifferentiableAt one_ne_zero
  have he := Chart.nabla_hessian g (vectorCoordinates x X) (scalar_contDiff_coordinates hu)
    (vectorCoordinates_differentiable hd)
  rw [vectorCoordinates_self, vectorCoordinates_self] at he
  unfold leviHessian
  rw [scalar_derivative_coordinates hf, (scalar_field_coordinates hu Y).fderiv_eq,
    scalar_derivative_coordinates (hu.mdifferentiableAt (by simp)),
    leviCivita_in_coordinates hg hx hm hX hd]
  exact he

end Riemannian
end MAKH
