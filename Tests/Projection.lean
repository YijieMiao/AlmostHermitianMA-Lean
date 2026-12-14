module

import MAKH

noncomputable section
open MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : E → ℝ} {x : E} {J : E → E →L[ℝ] E}
  (Γ : E →L[ℝ] E →L[ℝ] E)
  (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hJJ : ∀ X, J x (J x X) = -X)
  (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)

include hJ hu in
example (X Y : E) : ddc J u x X Y =
    extDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (dc J u y)) x
      (fun i : Fin 2 ↦ if i = 0 then X else Y) :=
  ddc_eq_extDeriv hu hJ X Y

include hJ hu hΓ hJJ in
example (ω : E → E → ℝ) (X : E) :
    2 * (ω X (J x X) + complexHessian J u x X (J x X)) =
      2 * ω X (J x X) + realHessian Γ u x X X + realHessian Γ u x (J x X) (J x X) +
        fderiv ℝ u x (covJ Γ J x (J x X) X - covJ Γ J x X (J x X)) :=
  real_projection hΓ hJJ hu hJ ω X

include hJ hu hΓ hJJ in
example {n : ℕ} (e : Fin n → E) :
    ∑ i, complexHessian J u x (e i) (J x (e i)) =
      (∑ i, (realHessian Γ u x (e i) (e i) + realHessian Γ u x (J x (e i)) (J x (e i)))) / 2 +
        fderiv ℝ u x ((2 : ℝ)⁻¹ • ∑ i, drift Γ J x (e i)) :=
  trace_projection hΓ hJJ hu hJ e

include hJ hu hJJ in
example (hmax : IsLocalMax u x) (X : E) :
    complexHessian J u x X (J x X) ≤ 0 :=
  complexHessian_nonpos hJJ hu hJ hmax X

include hJ hu hJJ in
example (hmin : IsLocalMin u x) (X : E) :
    0 ≤ complexHessian J u x X (J x X) :=
  complexHessian_nonneg hJJ hu hJ hmin X

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {v : V → ℝ} {y : V} {I : V → V →L[ℝ] V} {G : V →L[ℝ] V →L[ℝ] V}
  {n : ℕ} {ι : Type*} [Fintype ι]

example (hII : ∀ X, I y (I y X) = -X)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (he : ∀ i, e (.inr i) = I y (e (.inl i))) (b : OrthonormalBasis ι ℝ V) :
    (2 : ℝ)⁻¹ • ∑ i, drift G I y (e (.inl i)) =
      (4 : ℝ)⁻¹ • ∑ i, drift G I y (b i) :=
  drift_trace G hII e he b

example (hG : ∀ X Y, G X Y = G Y X) (hII : ∀ X, I y (I y X) = -X)
    (hv : ContDiffAt ℝ 2 v y) (hI : DifferentiableAt ℝ I y)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (he : ∀ i, e (.inr i) = I y (e (.inl i))) (b : OrthonormalBasis ι ℝ V) :
    ∑ i, complexHessian I v y (e (.inl i)) (I y (e (.inl i))) =
      (∑ i, realHessian G v y (b i) (b i)) / 2 +
        fderiv ℝ v y ((4 : ℝ)⁻¹ • ∑ i, drift G I y (b i)) :=
  trace_projection_orthonormal hG hII hv hI e he b
end
