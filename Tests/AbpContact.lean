module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ v w : E → ℝ} {x : E} {J : E → E →L[ℝ] E} {ω : E → Tensor E}
  {a ε L k : ℝ}
variable [FiniteDimensional ℝ E] {n : ℕ}

example (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (ω : E → Tensor E) (ε a : ℝ) (X : E) :
    localForm J ω φ x X (J x X) =
      (1-ε) * localForm J ω v x X (J x X) + ε * ω x X (J x X) +
        projected (J x) (tilt φ v ε a) x X +
        fderiv ℝ (difference φ v ε) x (drift 0 J x X) / 2 -
        a*ε * (‖X‖^2 + ‖J x X‖^2) :=
  contact_identity hφ hv hJ hj ω ε a X

example (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (hL : ‖J x‖ ≤ L) (hD : ‖fderiv ℝ J x‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω x X (J x X))
    (hp : ∀ X, 0 ≤ localForm J ω v x X (J x X))
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ k)
    (hx : x ∈ contactSet (tilt φ v ε a) (a*ε)) (X : E) :
    0 ≤ projected (J x) (tilt φ v ε a) x X ∧
    projected (J x) (tilt φ v ε a) x X ≤ localForm J ω φ x X (J x X) :=
  contact_projected hφ hv hJ hj hL hD hk hp hε hε' ha ha' hx X

example (hd : finrank ℝ E = 2*n)
    (hφ : ContDiffAt ℝ 2 φ x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x) (hj : ∀ X, J x (J x X) = -X)
    (hL : ‖J x‖ ≤ L) (hD : ‖fderiv ℝ J x‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω x X (J x X))
    (hω : ∀ X Y, ω x X Y = -ω x Y X)
    (ht : ∀ X Y, ω x (J x X) (J x Y) = ω x X Y)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω φ x X (J x X))
    (hpv : ∀ X, 0 ≤ localForm J ω v x X (J x X))
    (χ : Tensor E) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (J x X) (J x Y) = χ X Y)
    (hpχ : ∀ X, X ≠ 0 → 0 < χ X (J x X))
    {c : ℝ} (he : realWedge (localForm J ω φ x) (localForm_skew hω) ^ n =
      c • realWedge χ hs ^ n)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ k)
    (hx : x ∈ contactSet (tilt φ v ε a) (a*ε)) :
    |(fderiv ℝ (gradient (tilt φ v ε a)) x).det| ≤ (formOp (J x) χ).det * c^2 :=
  contact_det_density hd hφ hv hJ hj hL hD hk hω ht hp hpv χ hs htχ hpχ he hε hε' ha ha' hx

end MAKH.Abp
end
