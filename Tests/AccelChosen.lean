module
import MAKH
import Mathlib.Util.AssertNoSorry

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace
open MAKH MAKH.Accel MAKH.AH MeasureTheory MAKH.Profile MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "S₀" => MAKH.Paired.segment
set_option maxHeartbeats 2300000

example {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) {s : Set ℝ} {y : ℝ → M}
    {X Y : ∀ z, TangentSpace I₀ (y z)}
    (hX : ContinuousOn (fun z => (⟨y z,X z⟩ : TangentBundle I₀ M)) s)
    (hY : ContinuousOn (fun z => (⟨y z,Y z⟩ : TangentBundle I₀ M)) s) :
    ContinuousOn (fun z => hessian I₀ φ (y z) (X z) (Y z)) s :=
  MAKH.Accel.hessian_pair_cont hφ hX hY

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

example {A G N C : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hN : 0 ≤ N) (hC : 0 ≤ C) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r d L : ℝ},
      0 < r → r < ρ → 0 ≤ d → d*r ≤ 2 → 1 ≤ L →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (X : TangentSpace I₀ x), ‖X‖ = 1 → ∀ P, Radial (x:=x) X P →
      ∀ H : ℝ → TangentSpace I₀ x, ContinuousOn H S₀ →
      ∀ V : ∀ z, TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1),
      ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (h z) 1,V z⟩ : TangentBundle I₀ M)) S₀ →
      (∀ z ∈ S₀,
        let Y : TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1) :=
          curveVelocity I₀ (endpoint x X P (h z) (H z)) 0
        ‖H z‖ ≤ (d+N)*‖h z‖ ∧ ‖V z‖ ≤ 1+d*‖h z‖ ∧ ‖Y-V z‖ ≤ C*‖h z‖^2*(1+d)) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      let R := fun z => deriv (deriv (φ ∘ endpoint x X P (h z) (H z))) 0
      let Q := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) (V z) (V z)
      ContinuousOn R S₀ ∧ ContinuousOn Q S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,Q z ∂intervalLaw| ≤ K*L*r^2*(1+d) :=
  MAKH.Accel.replacement (E:=E) (M:=M) hA hG hN hC

example
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B K : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → r < ρ →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ S₀, MAKH.GeoPath.Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ S₀, ∀ W, P z 0 W = W) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W S₀ →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) S₀) →
      ContinuousOn U S₀ →
      (∀ z ∈ S₀,
        (∀ W, ‖U z W‖ = ‖W‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z W)) =
          P z 1 (U z (J x W))) ∧
        ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
        ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
          K * ‖h z‖^2) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p L : ℝ}, r*‖ξ‖ ≤ 1 → 1 ≤ p → 1 ≤ L →
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → ∀ P₀, Radial (x:=x) X P₀ →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h X
      let R := fun z => deriv (deriv (φ ∘ endpoint x X P₀ (h z) (H z))) 0
      let V := fun z => P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
      let Q := fun z => hessian I₀ φ (riemannianExp I₀ M x (h z)) (V z) (V z)
      ContinuousOn R S₀ ∧ ContinuousOn Q S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,Q z ∂intervalLaw| ≤ C*L*r^2*(1+(|ξ X|+|ξ (J x X)|)) :=
  MAKH.Accel.chosen_error hJ hw hm hA hG hB hK

assert_no_sorry MAKH.Accel.hessian_pair_cont
#print axioms MAKH.Accel.hessian_pair_cont
assert_no_sorry MAKH.Accel.replacement
#print axioms MAKH.Accel.replacement
assert_no_sorry MAKH.Accel.chosen_error
#print axioms MAKH.Accel.chosen_error

open MAKH.TwoPoint

example
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 →
      ∃ D : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ‖D‖ ≤ C ∧
      ∀ (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → r < ρ →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)),
      (∀ z ∈ S₀, MAKH.GeoPath.Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ S₀, ∀ W, P z 0 W = W) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W S₀ →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) S₀) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, r*‖ξ‖ ≤ 1 → 1 ≤ p →
      ∀ P₀, Radial (x:=x) X P₀ →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h X
      let d := |ξ X|+|ξ (J x X)|
      ∃ Z : ℝ → TangentSpace I₀ x, ContinuousOn Z S₀ ∧
        (∀ z ∈ S₀, P z 1 (Z z) =
          acceleration (leviCivitaConnection I₀ M) (endpoint x X P₀ (h z) (H z)) 0 ∧
          ‖Z z‖ ≤ C*r ∧ ‖Z z‖ ≤ C*r*(1+r*d)^2 ∧ ‖Z z - D (h z)‖ ≤ C*r^2*(1+d)) ∧
        ‖∫ z,Z z ∂intervalLaw‖ ≤ C*r^2*(1+d) ∧
        ‖∫ z,Z z ∂intervalLaw‖ ≤ C*r^2*(1+d+r*d^2) :=
  MAKH.Accel.chosen_acceleration hJ hw hm

example
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B K D : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → r < ρ →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ S₀, MAKH.GeoPath.Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ S₀, ∀ W, P z 0 W = W) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W S₀ →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) S₀) →
      ContinuousOn U S₀ →
      (∀ z ∈ S₀,
        (∀ W, ‖U z W‖ = ‖W‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z W)) =
          P z 1 (U z (J x W))) ∧
        ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
        ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
          K * ‖h z‖^2) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p L : ℝ}, r*‖ξ‖ ≤ 1 → 1 ≤ p → 1 ≤ L →
      ∀ P₀ : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
        TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P₀ Z)) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h
      let R := fun Z z => deriv (deriv (φ ∘ endpoint x Z (P₀ Z) (h z) (H Z z))) 0
      let t := |ξ X|+|ξ (J x X)|
      let Y := fun z => riemannianExp I₀ M x (h z)
      let V := fun z => P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
      let g := fun z => mvfderiv I₀ φ (Y z) (raw J (Y z) (V z) (V z))
      let S := ∫ z, endProjected J φ x h P U ξ p z X ∂intervalLaw
      ContinuousOn g S₀ →
      (∫ z,g z ∂intervalLaw) ≤ mvfderiv I₀ φ x (raw J x X X) +
        L*r^2 * ξ (raw J x X X) + D*L*r^2*(1+t) →
      S - 2 - mvfderiv I₀ φ x (raw J x X X) - L*r^2*ξ (raw J x X X) -
        C*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤
        (∫ z,R X z ∂intervalLaw) + (∫ z,R (J x X) z ∂intervalLaw) :=
  MAKH.Accel.pair_error hJ hw hm hA hG hB hK hD

assert_no_sorry MAKH.Accel.chosen_acceleration
#print axioms MAKH.Accel.chosen_acceleration
assert_no_sorry MAKH.Accel.pair_error
#print axioms MAKH.Accel.pair_error
