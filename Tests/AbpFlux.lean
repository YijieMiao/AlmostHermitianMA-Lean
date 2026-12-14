module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric MeasureTheory Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
  (J : E → E →L[ℝ] E) (η u : E → ℝ) (K : ℝ) (x : E)

example (hJ : ContDiffAt ℝ 1 J x) (hη : ContDiffAt ℝ 1 η x)
    (hu : ContDiffAt ℝ 2 u x) (k : ι) :
    fderiv ℝ (flux e J η u K k) x (e k) =
      η x ^ 2 * (fderiv ℝ u x (e k) * fderiv ℝ u x (column e J k x)) +
      η x ^ 2 * (u x + K) * (fderiv ℝ (fderiv ℝ u) x (e k) (column e J k x) +
        fderiv ℝ u x (drift 0 J x (e k))) +
      η x * (u x + K) * fderiv ℝ u x ((2 * fderiv ℝ η x (e k)) • column e J k x +
        η x • (fderiv ℝ (column e J k) x (e k) - drift 0 J x (e k))) :=
  flux_deriv e J η u K x hJ hη hu k

example [FiniteDimensional ℝ E] (ω : E → Tensor E) (hJ : ContDiffAt ℝ 1 J x)
    (hj : ∀ X, J x (J x X) = -X) (hη : ContDiffAt ℝ 1 η x)
    (hη₀ : 0 ≤ η x) (hη₁ : η x ≤ 1)
    (hu : ContDiffAt ℝ 2 u x) (hk : |u x| ≤ K)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω u x X (J x X))
    {T : ℝ} (ht : bgTrace e J ω x ≤ T) (he : ‖errorField e J η x‖ ≤ T) :
    η x * ‖fderiv ℝ u x‖ ≤ (∑ k, fderiv ℝ (flux e J η u K k) x (e k)) +
      (2*K*T + (2*K*T+1)^2) :=
  flux_estimate e J η u K x ω hJ hj hη hη₀ hη₁ hu hk hp ht he

end MAKH.Abp
end
