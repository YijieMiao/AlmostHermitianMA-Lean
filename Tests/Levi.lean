module

import MAKH

noncomputable section

open MAKH.Chart
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsChartMetric U g) (hx : x ∈ U)

include hg in
example : ContDiffOn ℝ ∞ (christoffel g) U := hg.christoffel_smooth

include hg hx in
example (X Y Z : E) :
    g x (christoffel g x X Y) Z =
      (fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y) / 2 :=
  hg.koszul hx X Y Z

include hg hx in
example (Γ : E →L[ℝ] E →L[ℝ] E) (ht : ∀ X Y, Γ X Y = Γ Y X)
    (hm : ∀ X Y Z, fderiv ℝ g x X Y Z = g x (Γ X Y) Z + g x Y (Γ X Z)) :
    Γ = christoffel g x := hg.unique hx ht hm

include hg hx in
example (X Y : E → E) :
    nabla g X Y x - nabla g Y X x = VectorField.lieBracket ℝ X Y x :=
  hg.torsion_free hx X Y

include hg hx in
example (X Y Z : E → E) (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun t ↦ g t (Y t) (Z t)) x (X x) =
      g x (nabla g X Y x) (Z x) + g x (Y x) (nabla g X Z x) :=
  hg.metric_compatible hx X hY hZ

example (f : E → ℝ) (X Y : E → E) (hf : ContDiffAt ℝ 2 f x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (fun t ↦ fderiv ℝ f t (Y t)) x (X x) - fderiv ℝ f x (nabla g X Y x) =
      realHessian (christoffel g x) f x (X x) (Y x) :=
  nabla_hessian g X hf hY

example (J : E → E →L[ℝ] E) (X Y : E → E) (hJ : DifferentiableAt ℝ J x)
    (hY : DifferentiableAt ℝ Y x) :
    nabla g X (fun t ↦ J t (Y t)) x - J x (nabla g X Y x) =
      covJ (christoffel g x) J x (X x) (Y x) :=
  nabla_endomorphism g X hJ hY

include hx in
example {J : E → E →L[ℝ] E} {ωg : E → E →L[ℝ] E →L[ℝ] ℝ}
    (ho : IsOpen U) (hω : ContDiffOn ℝ ∞ ωg U)
    (hJ : ContDiffOn ℝ ∞ J U) (hJJ : ∀ x ∈ U, ∀ X, J x (J x X) = -X)
    (halt : ∀ x ∈ U, ∀ X Y, ωg x X Y = -ωg x Y X)
    (h11 : ∀ x ∈ U, ∀ X Y, ωg x (J x X) (J x Y) = ωg x X Y)
    (hpos : ∀ x ∈ U, ∀ X, X ≠ 0 → 0 < ωg x X (J x X))
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (X : E) :
    let Γ := christoffel (metricOfForm ωg J) x
    2 * (ωg x X (J x X) + complexHessian J f x X (J x X)) =
      2 * ωg x X (J x X) + realHessian Γ f x X X + realHessian Γ f x (J x X) (J x X) +
        fderiv ℝ f x (drift Γ J x X) :=
  almostHermitian_real_projection ho hω hJ hJJ halt h11 hpos hx hf X
