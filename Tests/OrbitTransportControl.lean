module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 4400000

open MeasureTheory Profile


open Module MAKH.Intrinsic

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ {s : Set ℝ}, IsCompact s → ∀ (x : M) (h : ℝ → TangentSpace I₀ x),
      ContinuousOn h s → (∀ z ∈ s, ‖h z‖ < ρ) →
      ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ s, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ s, ∀ X, P z 0 X = X) ∧
        (∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
          P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) ∧
        (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X s →
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
            TangentBundle I₀ M)) s) ∧
        ContinuousOn U s ∧
        ∀ z ∈ s,
          (∀ X, ‖U z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) =
            P z 1 (U z (J x X))) ∧
          ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
          ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
            K * ‖h z‖^2 :=
  radial_family_full hJ hw hm

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

example {J : EndField E M} (hJ : IsComplexField J)
    (ho : ∀ x (X : TangentSpace I₀ x), ‖J x X‖ = ‖X‖)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : M} {h : ℝ → TangentSpace I₀ x} {R : ℝ},
    ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
    (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
    ∀ {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)}
      {U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x},
    (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) →
    (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
      P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) →
    (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖) →
    (∀ z ∈ Paired.segment, ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
      ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
        K * ‖h z‖^2) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
    let d := |ξ X| + |ξ (J x X)|
    d*R ≤ 1 →
    ∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment →
    (∀ z ∈ Paired.segment,
      let T := MAKH.Transport.T (J x) ξ p (h z) (U z)
      P z 1 (W z) = TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T X)) (P z 1 (T X))) →
    (∀ z ∈ Paired.segment, ‖W z - TwoPoint.raw J x X X‖ ≤ C * R * (1+d)) ∧
    ‖∫ z, W z - TwoPoint.raw J x X X ∂intervalLaw‖ ≤ C * R^2 * (1+d^2) :=
  raw_control hJ ho hB hK

example {J : EndField E M} {ωg : TwoField E M}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {x : M} {h : ℝ → TangentSpace I₀ x} {R : ℝ},
    ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
    (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
    ∀ {P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)}
      {U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x},
    (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) →
    (∀ z ∈ Paired.segment, ∀ t ∈ Icc (0:ℝ) 1,
      P z t (h z) = curveVelocity I₀ (maximalGeodesic I₀ M x (h z)) t) →
    (∀ X : ℝ → TangentSpace I₀ x, ContinuousOn X Paired.segment →
      ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (X z)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
    ContinuousOn U Paired.segment →
    (∀ z ∈ Paired.segment,
      (∀ X, ‖U z X‖ = ‖X‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) =
        P z 1 (U z (J x X))) ∧
      ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
      ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
        K * ‖h z‖^2) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
    let d := |ξ X| + |ξ (J x X)|
    d*R ≤ 1 →
    ∃ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment ∧
    (∀ z ∈ Paired.segment,
      let T := MAKH.Transport.T (J x) ξ p (h z) (U z)
      P z 1 (W z) = TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T X)) (P z 1 (T X))) ∧
    (∀ z ∈ Paired.segment, ‖W z - TwoPoint.raw J x X X‖ ≤ D * R * (1+d)) ∧
    ‖∫ z, W z - TwoPoint.raw J x X X ∂intervalLaw‖ ≤ D * R^2 * (1+d^2) :=
  raw_family hj hw hg hB hK

assert_no_sorry raw_family
#print axioms raw_family

assert_no_sorry norm_by_unit
#print axioms norm_by_unit
assert_no_sorry dual_cancellation
#print axioms dual_cancellation
assert_no_sorry drift_scalar_error
#print axioms drift_scalar_error
assert_no_sorry drift_velocity
#print axioms drift_velocity
assert_no_sorry raw_radial
#print axioms raw_radial
assert_no_sorry rawMap
#print axioms rawMap
assert_no_sorry smoothTriple_raw
#print axioms smoothTriple_raw
assert_no_sorry pairedRaw
#print axioms pairedRaw
assert_no_sorry pairedRaw_apply
#print axioms pairedRaw_apply
assert_no_sorry triple_radial_change
#print axioms triple_radial_change
assert_no_sorry radial_taylor
#print axioms radial_taylor
assert_no_sorry read_chart_tangent
#print axioms read_chart_tangent
assert_no_sorry pairSlope_smooth
#print axioms pairSlope_smooth
assert_no_sorry raw_pair_smooth
#print axioms raw_pair_smooth
assert_no_sorry pairSlope
#print axioms pairSlope
assert_no_sorry pairSlope_deriv
#print axioms pairSlope_deriv
assert_no_sorry pairSlope_eq
#print axioms pairSlope_eq
assert_no_sorry raw_control
#print axioms raw_control
assert_no_sorry radial_family_full
#print axioms radial_family_full

end MAKH.Orbit

