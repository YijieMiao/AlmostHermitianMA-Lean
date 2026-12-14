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
  radial_family hJ hw hm

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ A C ρ : ℝ, 0 < A ∧ 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {R : ℝ}, R < ρ →
      ContinuousOn h Paired.segment → (∫ z, h z ∂intervalLaw) = 0 →
      (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
        (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
        (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) ∧ ContinuousOn U Paired.segment ∧
        (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
          J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) ∧
        ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
        let V := fun z => MAKH.Transport.V (J x) ξ p (h z)
        let T := fun z => MAKH.Transport.T (J x) ξ p (h z) (U z)
        let H := Paired.chosen (J x) (nablaJ J x) ξ p h
        ContinuousOn V Paired.segment ∧ (∫ z, V z ∂intervalLaw) = 0 ∧
        ContinuousOn T Paired.segment ∧
        ∀ X : TangentSpace I₀ x,
          let d := |ξ X|+|ξ (J x X)|
          ContinuousOn (H X) Paired.segment ∧ (∫ z, H X z ∂intervalLaw) = 0 ∧
          ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (T z X)⟩ :
            TangentBundle I₀ M)) Paired.segment ∧
          (∀ z ∈ Paired.segment, J (riemannianExp I₀ M x (h z)) (P z 1 (T z X)) =
             P z 1 (T z (J x X))) ∧
          ((∫ z, ‖T z X‖^2 ∂intervalLaw) - ‖X‖^2 = ∫ z, ‖V z X‖^2 ∂intervalLaw) ∧
          (∫ z, ‖V z X‖^2 ∂intervalLaw) ≤ (d*R)^2 ∧
          (‖X‖ = 1 → ∀ {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ]
            TangentSpace I₀ (maximalGeodesic I₀ M x X t)}, Accel.Radial (x:=x) X F →
            ∀ z ∈ Paired.segment,
              let y := maximalGeodesic I₀ M x (h z) 1
              let Y : TangentSpace I₀ y := curveVelocity I₀
                (fun s => riemannianExp I₀ M (maximalGeodesic I₀ M x X s)
                  (F s (h z + s • H X z))) 0
              ‖H X z‖ ≤ (d+A)*‖h z‖ ∧ ‖P z 1 (T z X)‖ ≤ 1+d*‖h z‖ ∧
              ‖Y-P z 1 (T z X)‖ ≤ C * ‖h z‖^2 * (1+d)) :=
  comparison_fields hJ hw hm

example {s : Set ℝ} {x : M} {y : ℝ → M}
    {P : ∀ z, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (y z)}
    (hP : ∀ z ∈ s, ∃ U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ (y z), ∀ X, P z X = U X)
    (hc : ∀ X, ContinuousOn (fun z => (⟨y z,P z X⟩ : TangentBundle I₀ M)) s)
    {W : ∀ z, TangentSpace I₀ (y z)}
    (hw : ContinuousOn (fun z => (⟨y z,W z⟩ : TangentBundle I₀ M)) s) :
    ∃ w : ℝ → TangentSpace I₀ x, ContinuousOn w s ∧
      ∀ z ∈ s, P z (w z) = W z ∧ ‖w z‖ = ‖W z‖ ∧
        ∀ X, ⟪X,w z⟫ = ⟪P z X,W z⟫ :=
  continuous_inverse hP hc hw

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {χ : TwoField E M} (hχ : IsPositiveForm J χ) {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {φ F W : M → ℝ} {b K L : ℝ},
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) 2 φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) →
      K ∈ upperBounds (hessianValues (I:=I₀) φ W) → 0 ≤ K → 1 ≤ L →
      ∀ x y : M, 0 < W y → W y ≤ 2 * W x → K * W x ≤ 4*L →
      ∀ Y Z : TangentSpace I₀ y,
        |hessian I₀ φ y Y Z| ≤ A * L * ‖Y‖ * ‖Z‖ :=
  hessian_in_units hJ hw hm hχ hG n

example {φ : M → ℝ} {y : M} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {A L C r d D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : ∀ Y Z : TangentSpace I₀ y, |hessian I₀ φ y Y Z| ≤ A * L * ‖Y‖ * ‖Z‖)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 ≤ d) (hD : d*r ≤ D)
    {Y T : TangentSpace I₀ y}
    (hT : ‖T‖ ≤ 1+d*r) (hY : ‖Y-T‖ ≤ C*r^2*(1+d)) :
    |hessian I₀ φ y Y Y - hessian I₀ φ y T T| ≤
      (A*C*(C+2)*(1+D))*L*r^2*(1+d) :=
  velocity_hessian hφ hA hL hC hH hr hr' hd hD hT hY

assert_no_sorry family_ode
#print axioms family_ode
assert_no_sorry connection_cont_on
#print axioms connection_cont_on
assert_no_sorry family_chart
#print axioms family_chart
assert_no_sorry radial_contMDiff
#print axioms radial_contMDiff
assert_no_sorry radial_cont
#print axioms radial_cont
assert_no_sorry radial_md
#print axioms radial_md
assert_no_sorry radial_in_chart
#print axioms radial_in_chart
assert_no_sorry parallel_coord_cont
#print axioms parallel_coord_cont
assert_no_sorry cont_inner_map
#print axioms cont_inner_map
assert_no_sorry unitary_cont
#print axioms unitary_cont
assert_no_sorry coefficient_cont
#print axioms coefficient_cont
assert_no_sorry parallel_cont
#print axioms parallel_cont
assert_no_sorry radial_family
#print axioms radial_family
assert_no_sorry fields
#print axioms fields
assert_no_sorry lifted_affine
#print axioms lifted_affine
assert_no_sorry affine_blocks
#print axioms affine_blocks
assert_no_sorry vector_error
#print axioms vector_error
assert_no_sorry comparison_fields
#print axioms comparison_fields
assert_no_sorry continuous_inverse
#print axioms continuous_inverse
assert_no_sorry hessian_in_units
#print axioms hessian_in_units
assert_no_sorry velocity_hessian
#print axioms velocity_hessian

end MAKH.Orbit
