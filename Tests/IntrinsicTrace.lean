module

import MAKH

open MAKH.Intrinsic MAKH.Chart
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {J : V → V →L[ℝ] V}
  {u : V → ℝ} {x : V} (hJJ : ∀ X, J x (J x X) = -X)
  (ho : ∀ X, ‖J x X‖ = ‖X‖) (hd : Module.finrank ℝ V = 2 * n)

example (X Y : V) :
    deformedForm J u x X Y = ⟪J x X, Y⟫ + complexHessian J u x X Y :=
  deformedForm_apply J u x X Y

include hJJ ho hd in
example {Γ : V →L[ℝ] V →L[ℝ] V} (hΓ : ∀ X Y, Γ X Y = Γ Y X)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ∃ e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V, (∀ i, e (.inr i) = J x (e (.inl i))) ∧
      (∑ i, deformedForm J u x (e (.inl i)) (J x (e (.inl i)))) =
        n + (∑ i, realHessian Γ u x (b i) (b i)) / 2 +
          fderiv ℝ u x ((4 : ℝ)⁻¹ • ∑ i, drift Γ J x (b i)) :=
  exists_deformed_trace hJJ ho hd hΓ hu hJ b
