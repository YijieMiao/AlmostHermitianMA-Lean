module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg : TwoField E M}
  {φ : M → ℝ} {x : M} {B C N r L p q a d : ℝ} 

open MAKH.TwoPoint MAKH.OrbitCenter

set_option synthInstance.maxSize 4096

example {D w₀ : ℝ} (hD : 0 ≤ D) (hw₀ : 0 < w₀) (G : ℝ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ {K W L r t : ℝ}, k < K → w₀ ≤ W → K * W ≤ 4 * L →
      0 < r → r < δ → 0 ≤ t → t ≤ 2 * G → D * (r+L⁻¹) * t^2 ≤ 1 :=
  MAKH.Profile.absorption_small hD hw₀ G

example {h : ℝ → TangentSpace I₀ x}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hφx : φ x ≤ 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 ≤ N) (hn : ∀ v, ‖nablaJ J x v‖ ≤ N * ‖v‖)
    (hr : 0 < r) (hL : 0 < L) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : -1 ≤ q) (hq' : q ≤ 0)
    (hh : ContinuousOn h Paired.segment) (hsize : ∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r)
    (hc : cost intervalLaw id B h = r^2)
    (ha : 2*(absorptionConstant B C N + 1) ≤ a)
    (hd : 2*(absorptionConstant B C N)^2 ≤ d) (hd' : 0 < d)
    (P : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x X t)) (X : TangentSpace I₀ x)
    (hX : ‖X‖ = 1) (S : ℝ) :
    let w := fun y => profilePhi a d (φ y)
    let W := base (I:=I₀) w x
    let ξ := fderiv ℝ W 0
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    let c := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    let t := |ξ X|+|ξ (J x X)|
    let R := fun Z z => deriv (deriv (φ ∘ Accel.endpoint x Z (P Z) (h z) (H Z z))) 0
    absorptionConstant B C N * (r+L⁻¹) * t^2 ≤ 1 →
    S - 2 - mvfderiv I₀ φ x (raw J x X X) - L*r^2*ξ (raw J x X X) -
      C*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤
      (∫ z, R X z ∂intervalLaw) + (∫ z, R (J x X) z ∂intervalLaw) →
    radialValue x φ w B r p q L h H P X + radialValue x φ w B r p q L h H P (J x X) ≤
      c * projected J φ x X - S :=
  MAKH.Profile.radial_absorption hj hw hg hφ hφx hB hC hN hn hr hL hp hp' hq hq' hh hsize hc ha hd hd' P X hX S

example {M : Type*} [MetricSpace M] {ρ w₀ D G G₂ : ℝ}
    (hρ : 0 < ρ) (hw₀ : 0 < w₀) (hD : 0 ≤ D) (hG : 0 ≤ G) (hG₂ : 0 ≤ G₂)
    (a d Z : ℝ) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ {φ : M → ℝ} {x : M} {K L r t g : ℝ},
      (∀ u, φ u ∈ Icc (-Z) 0) → (∀ u v, |φ u-φ v| ≤ G*dist u v) →
      let W := fun y => Real.exp (profilePhi a d (φ y))
      k < K → w₀ ≤ W x → K * W x ≤ 4 * L → 0 < r → r < δ →
      0 ≤ t → t ≤ 2 * G₂ → g ≤ G₂ →
      D*(r+L⁻¹)*t^2 ≤ 1 ∧ (∀ y, dist x y ≤ 4*r → W y ≤ 2*W x) ∧
      1 ≤ L ∧ t^2 ≤ L ∧ 4*r < ρ ∧ 2*g*(4*r) ≤ 1 :=
  MAKH.Profile.absorption_scale hρ hw₀ hD hG hG₂ a d Z

assert_no_sorry MAKH.Profile.absorption_scale
#print axioms MAKH.Profile.absorption_scale
assert_no_sorry MAKH.Profile.absorptionConstant
#print axioms MAKH.Profile.absorptionConstant
assert_no_sorry MAKH.Profile.absorption_nonneg
#print axioms MAKH.Profile.absorption_nonneg
assert_no_sorry MAKH.Profile.absorption_small
#print axioms MAKH.Profile.absorption_small
assert_no_sorry MAKH.Profile.absorption_cost
#print axioms MAKH.Profile.absorption_cost
assert_no_sorry MAKH.Profile.absorb_twice
#print axioms MAKH.Profile.absorb_twice
assert_no_sorry MAKH.Profile.radial_absorption
#print axioms MAKH.Profile.radial_absorption

end MAKH.Profile
