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
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ F : M → ℝ} {b R R₀ : ℝ} {Ω : ℝ → ℝ}, solution n hw hχ φ F b →
      IsDataModulus F Ω R₀ → R ≤ R₀ →
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h Paired.segment →
      (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
        J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
      (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
      ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
        (Y V : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧ ContinuousOn Y Paired.segment ∧
      (∀ z ∈ Paired.segment, (Y z).PosDef) ∧ ContinuousOn V Paired.segment ∧
      (∫ z, V z ∂intervalLaw) = 0 ∧ (∀ z ∈ Paired.segment, ‖V z‖ ≤ 2*‖ξ‖*R) ∧
      (∀ X, 2*Paired.matVal A (f X) = 2*‖X‖^2 + hessian I₀ φ x X X +
        hessian I₀ φ x (J x X) (J x X) + mvfderiv I₀ φ x (TwoPoint.raw J x X X)) ∧
      ∀ z ∈ Paired.segment, Real.log A.det.re - Real.log (Y z).det.re ≤ Ω R + C * R ∧
        ∀ X, let y := riemannianExp I₀ M x (h z)
             let Z : TangentSpace I₀ y := P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
             2*Paired.matVal (star (1+V z)*Y z*(1+V z)) (f X) =
               2*‖Z‖^2 + hessian I₀ φ y Z Z + hessian I₀ φ y (J y Z) (J y Z) +
               mvfderiv I₀ φ y (TwoPoint.raw J y Z Z) :=
  pullback_family_c2 hd hj hw hχ hg

example [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {φ F : M → ℝ} {b R R₀ : ℝ} {Ω : ℝ → ℝ}, solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → IsDataModulus F Ω R₀ → R ≤ R₀ →
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h Paired.segment →
      (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
        J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
      (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
        TangentBundle I₀ M)) Paired.segment) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p →
      ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
        (Y V : ℝ → Matrix (Fin n) (Fin n) ℂ),
      (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧ ContinuousOn Y Paired.segment ∧
      (∀ z ∈ Paired.segment, (Y z).PosDef) ∧ ContinuousOn V Paired.segment ∧
      (∫ z, V z ∂intervalLaw) = 0 ∧ (∀ z ∈ Paired.segment, ‖V z‖ ≤ 2*‖ξ‖*R) ∧
      (∀ X, 2*Paired.matVal A (f X) = 2*‖X‖^2 + hessian I₀ φ x X X +
        hessian I₀ φ x (J x X) (J x X) + mvfderiv I₀ φ x (TwoPoint.raw J x X X)) ∧
      ∀ z ∈ Paired.segment, Real.log A.det.re - Real.log (Y z).det.re ≤ Ω R + C * R ∧
        ∀ X, let y := riemannianExp I₀ M x (h z)
             let Z : TangentSpace I₀ y := P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
             2*Paired.matVal (star (1+V z)*Y z*(1+V z)) (f X) =
               2*‖Z‖^2 + hessian I₀ φ y Z Z + hessian I₀ φ y (J y Z) (J y Z) +
               mvfderiv I₀ φ y (TwoPoint.raw J y Z Z) :=
  pullback_family hd hj hw hχ hg

assert_no_sorry endpoint_isometry
#print axioms endpoint_isometry
assert_no_sorry transported_matrix
#print axioms transported_matrix
assert_no_sorry frame_matrix_cont
#print axioms frame_matrix_cont
assert_no_sorry unweighted_cont
#print axioms unweighted_cont
assert_no_sorry complex_at_centre
#print axioms complex_at_centre
assert_no_sorry form_diagonal
#print axioms form_diagonal
assert_no_sorry point_matrix
#print axioms point_matrix
assert_no_sorry potential_pair_local
#print axioms potential_pair_local
assert_no_sorry potential_pair_change
#print axioms potential_pair_change
assert_no_sorry potential_pair_cont
#print axioms potential_pair_cont
assert_no_sorry pullback_family_c2
#print axioms pullback_family_c2
assert_no_sorry pullback_family
#print axioms pullback_family
assert_no_sorry coordEquiv
#print axioms coordEquiv
assert_no_sorry coord_equiv_apply
#print axioms coord_equiv_apply
assert_no_sorry coord_units
#print axioms coord_units
assert_no_sorry fixed_basis
#print axioms fixed_basis
assert_no_sorry matrixScale
#print axioms matrixScale
assert_no_sorry matrixScale_mulVec
#print axioms matrixScale_mulVec
assert_no_sorry matrixScale_norm
#print axioms matrixScale_norm
assert_no_sorry matrixScale_quadratic
#print axioms matrixScale_quadratic

end MAKH.Orbit

