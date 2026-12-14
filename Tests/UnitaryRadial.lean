module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B K ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < ρ ∧
      ∀ (x : M) (v : TangentSpace I₀ x), ‖v‖ < ρ →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t))
        (A D U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x v) P ∧ (∀ X, P 0 X = X) ∧
        A 0 = J x ∧ D 0 = nablaJ J x v ∧ U 0 = ContinuousLinearMap.id ℝ _ ∧
        ∀ t ∈ Icc (0:ℝ) 1,
          P t v = curveVelocity I₀ (maximalGeodesic I₀ M x v) t ∧
          (∀ X, P t (A t X) = J (maximalGeodesic I₀ M x v t) (P t X)) ∧
          (∀ X, P t (D t X) = nablaJ J (maximalGeodesic I₀ M x v t) (P t v) (P t X)) ∧
          HasDerivWithinAt A (D t) (Icc 0 1) t ∧
          HasDerivWithinAt U ((MAKH.Transport.generator (A t) (D t)).comp (U t)) (Icc 0 1) t ∧
          (∀ X, ‖U t X‖ = ‖X‖ ∧ J (maximalGeodesic I₀ M x v t) (P t (U t X)) =
            P t (U t (J x X))) ∧
          ‖MAKH.Transport.generator (A t) (D t) - MAKH.Transport.R (J x) (nablaJ J x) v‖ ≤
            (K+B^2)/2 * ‖v‖^2 ∧
          ‖U t - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖v‖ / 2 ∧
          ‖U t - (ContinuousLinearMap.id ℝ _ + t • MAKH.Transport.R (J x) (nablaJ J x) v)‖ ≤
            (K/2 + 3*B^2/4) * ‖v‖^2 :=
  uniform_radial hJ hw hm

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : M, (∀ v, ‖nablaJ J x v‖ ≤ B * ‖v‖) ∧
      ∀ v : TangentSpace I₀ x,
        let D := nablaJ J x v
        let C := (1/2:ℝ) • D.comp (J x)
        (∀ X, D (J x X) = -J x (D X)) ∧
        (∀ X Y, ⟪D X,Y⟫ = -⟪X,D Y⟫) ∧
        (∀ X Y, ⟪C X,Y⟫ = -⟪X,C Y⟫) ∧
        (∀ X, C (J x X) - J x (C X) = -D X) :=
  corrected_metric hJ hw hm

assert_no_sorry uniform_radial
assert_no_sorry corrected_metric
#print axioms uniform_radial
#print axioms corrected_metric

end MAKH.GeoPath
