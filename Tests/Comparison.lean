module

import MAKH

open MAKH Matrix
open scoped ComplexOrder MatrixOrder

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [Nonempty M]
  [Fintype ι] [DecidableEq ι]

-- MA §2.1. Expand the chart representative instead of using localPotential.
example (φ F G : M → ℝ) (b : ℝ) (J : M → E → E →L[ℝ] E)
    (V : M → (ι → ℂ) → E) (A : M → Matrix ι ι ℂ)
    (hφ : Continuous φ)
    (hu : ∀ x, ContDiffAt ℝ 2 (φ ∘ (chartAt E x).symm) (chartAt E x x))
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hA : ∀ x, (A x).PosDef)
    (hQ : ∀ x v, (star v ⬝ᵥ A x *ᵥ v).re = (star v ⬝ᵥ v).re +
      Chart.complexHessian (J x) (φ ∘ (chartAt E x).symm) (chartAt E x x)
        (V x v) (J x (chartAt E x x) (V x v)))
    (he : ∀ x, (A x).det.re = Real.exp (F x + b - G x)) :
    ∃ x y, (∀ z, φ x ≤ φ z) ∧ (∀ z, φ z ≤ φ y) ∧
      1 ≤ A x ∧ A y ≤ 1 ∧ G x - F x ≤ b ∧ b ≤ G y - F y :=
  normalization_bounds φ F G b J V A hφ hu hJ hJJ hA hQ he

variable {F G φ w : M → ℝ} {b c : ℝ} {J : M → E → E →L[ℝ] E}
  {V : M → (ι → ℂ) → E} {A B : M → Matrix ι ι ℂ}

example (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ha : InUnitaryCoordinates J V G F φ b A)
    (hb : InUnitaryCoordinates J V G F w c B) : b = c :=
  normalization_unique hJ hJJ ha hb

example {K L : ℝ}
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hJJ : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (ha : InUnitaryCoordinates J V G F φ b A)
    (hf : ∀ x, |F x| ≤ K) (hg : ∀ x, |G x| ≤ L) :
    |b| ≤ K + L ∧ ∀ z, Real.exp (-(2 * (K + L))) ≤ (A z).det.re ∧
      (A z).det.re ≤ Real.exp (2 * (K + L)) :=
  normalization_uniform hJ hJJ ha hf hg
