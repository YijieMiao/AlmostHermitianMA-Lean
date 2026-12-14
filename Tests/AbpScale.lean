module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.Strong MAKH.Chart Filter Topology Module Metric Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ v : E → ℝ} {z x : E} {J : E → E →L[ℝ] E} {ω : E → Tensor E}
  {a ε L k R : ℝ}
variable [FiniteDimensional ℝ E] {n : ℕ} {χ : E → Tensor E}

example (hd : finrank ℝ E = 2*n) (hR : 0 < R) (hR' : R ≤ 1)
    (hφ : ContDiffAt ℝ 2 φ (rescale z R x)) (hv : ContDiffAt ℝ 2 v (rescale z R x))
    (hJ : DifferentiableAt ℝ J (rescale z R x))
    (hj : ∀ X, J (rescale z R x) (J (rescale z R x) X) = -X)
    (hL : ‖J (rescale z R x)‖ ≤ L) (hD : ‖fderiv ℝ J (rescale z R x)‖ ≤ L)
    (hk : ∀ X, k * ‖X‖^2 ≤ ω (rescale z R x) X (J (rescale z R x) X))
    (hω : ∀ X Y, ω (rescale z R x) X Y = -ω (rescale z R x) Y X)
    (ht : ∀ X Y, ω (rescale z R x) (J (rescale z R x) X) (J (rescale z R x) Y) =
      ω (rescale z R x) X Y)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J ω φ (rescale z R x) X (J (rescale z R x) X))
    (hpv : ∀ X, X ≠ 0 → 0 < localForm J ω v (rescale z R x) X (J (rescale z R x) X))
    (hs : ∀ X Y, χ (rescale z R x) X Y = -χ (rescale z R x) Y X)
    (htχ : ∀ X Y, χ (rescale z R x) (J (rescale z R x) X) (J (rescale z R x) Y) =
      χ (rescale z R x) X Y)
    (hpχ : ∀ X, X ≠ 0 → 0 < χ (rescale z R x) X (J (rescale z R x) X))
    {c : ℝ} (he : realWedge (localForm J ω φ (rescale z R x)) (localForm_skew hω) ^ n =
      c • realWedge (χ (rescale z R x)) hs ^ n)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : 0 < a) (ha' : a*(1+7/2*L^2) ≤ R^2*k)
    (hx : x ∈ contactSet (tilt (φ ∘ rescale z R) (v ∘ rescale z R) ε a) (a*ε)) :
    |(fderiv ℝ (gradient (tilt (φ ∘ rescale z R) (v ∘ rescale z R) ε a)) x).det| ≤
      (formOp (J (rescale z R x)) (R^2 • χ (rescale z R x))).det * c^2 :=
  scaled_contact_det hd hR hR' hφ hv hJ hj hL hD hk hω ht hp hpv hs htχ hpχ he hε hε' ha ha' hx

end MAKH.Abp
end
