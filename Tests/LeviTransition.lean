module

import MAKH

noncomputable section
open MAKH.Chart Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set E} {x : E} {g h : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E}
  {J K : E → E →L[ℝ] E} {u : E → ℝ}
  (hF : ContDiffAt ℝ 2 F x) (hu : ContDiffAt ℝ 2 u (F x))
  (hJ : DifferentiableAt ℝ J x) (hK : DifferentiableAt ℝ K (F x))
  (hJK : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ F t (J t Y) = K (F t) (fderiv ℝ F t Y))

include hF hu hK hJK in
example (X Y : E) :
    complexHessian J (u ∘ F) x X Y =
      complexHessian K u (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) :=
  complexHessian_transition hF hu hK hJK X Y

variable [FiniteDimensional ℝ E]
  (hg : IsChartMetric U g) (hh : IsChartMetric V h) (hx : x ∈ U) (hy : F x ∈ V)
  (hs : Function.Surjective (fderiv ℝ F x))
  (hp : ∀ᶠ t in 𝓝 x, ∀ Y Z, g t Y Z = h (F t) (fderiv ℝ F t Y) (fderiv ℝ F t Z))

include hg hh hx hy hF hs hp

example (X Y : E) :
    fderiv ℝ F x (christoffel g x X Y) =
      christoffel h (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) +
        fderiv ℝ (fderiv ℝ F) x X Y :=
  christoffel_transition hg hh hx hy hF hs hp X Y

include hu in
example (X Y : E) :
    realHessian (christoffel g x) (u ∘ F) x X Y =
      realHessian (christoffel h (F x)) u (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) :=
  realHessian_transition hg hh hx hy hF hs hp hu X Y

include hJ hK hJK in
example (X : E) :
    fderiv ℝ F x (drift (christoffel g x) J x X) =
      drift (christoffel h (F x)) K (F x) (fderiv ℝ F x X) :=
  drift_transition hg hh hx hy hF hs hp hJ hK hJK X
