module
import MAKH
import Mathlib.Util.AssertNoSorry

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
open MAKH MAKH.Accel
open MeasureTheory MAKH.Profile
open MAKH.Paired (Data Maximizes Q weightForm)
open MAKH.OrbitCenter (SmoothFrame Frame)
local notation "S₀" => MAKH.Paired.segment

set_option maxHeartbeats 2200000

section Geometry


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

example (p : M) {γ : ℝ → M}
    (hγ : ContMDiffAt 𝓘(ℝ) I₀ ∞ γ 0) (hp : γ 0 ∈ (extChartAt I₀ p).source) :
    let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ 0)
    let c := extChartAt I₀ p ∘ γ
    T (acceleration (leviCivitaConnection I₀ M) γ 0) =
      deriv (deriv c) 0 + MAKH.Accel.coeff E p (c 0) (deriv c 0) (deriv c 0) :=
  MAKH.Accel.read_acceleration p hγ hp

example (p : M) {x : M} (hx : x ∈ (extChartAt I₀ p).source)
    (U : TangentSpace I₀ x) :
    let c := extChartAt I₀ p ∘ maximalGeodesic I₀ M x U
    let X := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x U
    deriv c 0 = X ∧ deriv (deriv c) 0 = -MAKH.Accel.coeff E p (extChartAt I₀ p x) X X :=
  MAKH.Accel.geodesic_jet p hx U

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

example {x : M} {X : TangentSpace I₀ x}
  {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (p : M) (hx : x ∈ (extChartAt I₀ p).source)
    (hp : Radial (x:=x) X P) (V H : TangentSpace I₀ x)
    (hy : riemannianExp I₀ M x V ∈ (extChartAt I₀ p).source) :
    let y := MAKH.Accel.endpoint x X P V H
    ContMDiffAt 𝓘(ℝ) I₀ ∞ y 0 ∧ y 0 = riemannianExp I₀ M x V ∧
    (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (y 0) (acceleration (leviCivitaConnection I₀ M) y 0) =
      form (extChartAt I₀ p ∘ geom E p) (MAKH.Accel.coeff E p)
        ((extChartAt I₀ p x,(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x V),(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x X,(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x H) :=
  MAKH.Accel.actual p hx hp V H hy

example {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ x : M, Expansion E B ρ K x :=
  MAKH.Accel.expansion_uniform hB

example (x : M) (V : TangentSpace I₀ x)
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x V t)}
    (hp : MAKH.GeoPath.Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x V) P)
    (h0 : ∀ W, P 0 W = W)
    {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {K : ℝ} (hk : ∀ y : M, dist x y ≤ ‖V‖ → ∀ U W : TangentSpace I₀ y,
      |hessian I₀ φ y U W| ≤ K*‖U‖*‖W‖)
    (Z : TangentSpace I₀ x) :
    |mvfderiv I₀ φ (maximalGeodesic I₀ M x V 1) (P 1 Z) - mvfderiv I₀ φ x Z| ≤
      K*‖V‖*‖Z‖ :=
  MAKH.Accel.dphi_change x V hp h0 hφ hk Z

example (x : M) {δ : ℝ} {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    (v H : TangentSpace I₀ x) :
    let U := OrbitCenter.endpoint φ F
    let A := deriv (gauge x F X P) 0
    let D := deriv (deriv (gauge x F X P)) 0
    let Y := (X,tilt A v H)
    HasDerivAt (deriv (φ ∘ MAKH.Accel.endpoint x X P v H))
      (fderiv ℝ (fderiv ℝ U) (0,v) Y Y + fderiv ℝ U (0,v) (0,extra A D v H)) 0 :=
  MAKH.Accel.endpoint_second x hf hδ hp hφ v H

example (x : M) {δ C : ℝ} {F : Frame (I:=I₀) x} (hf : SmoothFrame δ F)
    (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) (hC : 0 ≤ C)
    (hb : ∀ Z : TangentSpace I₀ x, ‖Z‖ = 1 →
      ‖alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X)
        (fun t : ℝ => F (t • X) Z) 0‖ ≤ C) :
    ‖deriv (gauge x F X P) 0‖ ≤ C :=
  MAKH.Accel.gauge_slope x hf hδ hp hC hb

variable {δ ρ B m p q r L : ℝ} {ψ : ℝ → ℝ}

example (x : M) {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {w : TangentSpace I₀ x → ℝ} {h H : ℝ → TangentSpace I₀ x}
    (hd : Data m ρ B r p q L (OrbitCenter.base (I:=I₀) φ x) w
      (OrbitCenter.endpoint φ F) ψ h)
    (hmax : Maximizes m ρ B (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h)
    (hH : ContinuousOn H S₀) (hH₀ : (∫ z,H z ∂intervalLaw) = 0) :
    let u := OrbitCenter.base (I:=I₀) φ x
    let U := OrbitCenter.endpoint φ F
    let A := deriv (gauge x F X P) 0
    let Y := fun z => H z + A (h z)
    let R := fun z => deriv (deriv (φ ∘ MAKH.Accel.endpoint x X P (h z) (H z))) 0
    ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧ ContinuousOn R S₀ ∧
    0 ≤ Q B r p q L u w U h X Y ∧
    Q B r p q L u w U h X Y =
      L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B r p q (fderiv ℝ w 0 X) h H) +
      fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z,R z ∂intervalLaw :=
  MAKH.Accel.radial_Q x hf hδ hp hφ hd hmax hH hH₀

end Geometry

section Averaging


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)


example [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∃ D : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ‖D‖ ≤ K ∧
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ S : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (V z) t),
      (∀ z ∈ S₀, MAKH.GeoPath.Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x (V z)) (S z)) →
      (∀ z ∈ S₀, ∀ W, S z 0 W = W) →
      (∀ W, ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,S z 1 W⟩ :
        TangentBundle I₀ M)) S₀) →
      ∃ Z : ℝ → TangentSpace I₀ x, ContinuousOn Z S₀ ∧
        (∀ z ∈ S₀, S z 1 (Z z) =
          acceleration (leviCivitaConnection I₀ M) (MAKH.Accel.endpoint x X P (V z) (H z)) 0 ∧
          ‖Z z‖ ≤ K*a ∧ ‖Z z - D (V z)‖ ≤ K*(a+b)*a) ∧
        ‖∫ z, Z z ∂intervalLaw‖ ≤ K*(a+b)*a ∧
        ∀ (g : ℝ → TangentSpace I₀ x →L[ℝ] ℝ) (l : TangentSpace I₀ x →L[ℝ] ℝ) (δ : ℝ),
          ContinuousOn g S₀ → 0 ≤ δ → (∀ z ∈ S₀, ‖g z - l‖ ≤ δ) →
          |∫ z, g z (Z z) ∂intervalLaw| ≤ ‖l‖*(K*(a+b)*a) + δ*(K*a) :=
  MAKH.Accel.averaged hB

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]

example {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ S : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (V z) t),
      (∀ z ∈ S₀, MAKH.GeoPath.Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x (V z)) (S z)) →
      (∀ z ∈ S₀, ∀ W, S z 0 W = W) →
      (∀ W, ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (V z) 1,S z 1 W⟩ :
        TangentBundle I₀ M)) S₀) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ L : ℝ, 0 ≤ L →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ L*‖U‖*‖W‖) →
      let y := fun z => endpoint x X P (V z) (H z)
      let R := fun z => deriv (deriv (φ ∘ y z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (V z) 1)
        (curveVelocity I₀ (y z) 0) (curveVelocity I₀ (y z) 0)
      ContinuousOn R S₀ ∧ ContinuousOn T S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,T z ∂intervalLaw| ≤
        ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + L*a*(K*a) :=
  MAKH.Accel.integrated hB

example {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
      ∀ V H : ℝ → TangentSpace I₀ x, ContinuousOn V S₀ → ContinuousOn H S₀ →
      (∫ z, V z ∂intervalLaw) = 0 →
      ∀ a b : ℝ, 0 ≤ a → a < ρ → 0 ≤ b → b ≤ B →
      (∀ z ∈ S₀, ‖V z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      ∀ P, Radial (x:=x) X P →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ L : ℝ, 0 ≤ L →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ L*‖U‖*‖W‖) →
      let y := fun z => endpoint x X P (V z) (H z)
      let R := fun z => deriv (deriv (φ ∘ y z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (V z) 1)
        (curveVelocity I₀ (y z) 0) (curveVelocity I₀ (y z) 0)
      ContinuousOn R S₀ ∧ ContinuousOn T S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,T z ∂intervalLaw| ≤
        ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + L*a*(K*a) :=
  MAKH.Accel.radial_hessian hB

example {B : ℝ} (hB : 1 ≤ B) :
    ∃ δ R C K : ℝ, 0 < δ ∧ 0 < R ∧ 0 < C ∧ 0 < K ∧
      ∀ x : M, ∃ F : Frame (I:=I₀) x, SmoothFrame δ F ∧
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
        (A : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x), Radial (x:=x) X P ∧
        A = deriv (gauge x F X P) 0 ∧ ‖A‖ ≤ C ∧
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∀ (h H : ℝ → TangentSpace I₀ x) (w : TangentSpace I₀ x → ℝ) (ψ : ℝ → ℝ)
        (m ρ B₀ r p q L : ℝ),
      Data m ρ B₀ r p q L (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h →
      Maximizes m ρ B₀ (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h →
      ContinuousOn H S₀ → (∫ z,H z ∂intervalLaw) = 0 →
      ∀ a b N : ℝ, 0 ≤ a → a < R → 0 ≤ b → b ≤ B → 0 ≤ N →
      (∀ z ∈ S₀, ‖h z‖ ≤ a) → (∀ z ∈ S₀, ‖H z‖ ≤ b) →
      (∀ y : M, dist x y ≤ a → ∀ U W : TangentSpace I₀ y,
        |hessian I₀ φ y U W| ≤ N*‖U‖*‖W‖) →
      let Y := fun z => H z + A (h z)
      let u := OrbitCenter.base (I:=I₀) φ x
      let U := OrbitCenter.endpoint φ F
      let v := fun z => curveVelocity I₀ (MAKH.Accel.endpoint x X P (h z) (H z)) 0
      let T := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) (v z) (v z)
      ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧
      (∀ z ∈ S₀, ‖Y z‖ ≤ b + C*a) ∧ ContinuousOn T S₀ ∧
      0 ≤ Q B₀ r p q L u w U h X Y ∧
      |Q B₀ r p q L u w U h X Y -
        (L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B₀ r p q (fderiv ℝ w 0 X) h H) +
        fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z,T z ∂intervalLaw)| ≤
          ‖mvfderiv I₀ φ x‖*(K*(a+b)*a) + N*a*(K*a) :=
  MAKH.Accel.radial_comparison hB

end Averaging

-- AccelActual
assert_no_sorry MAKH.Accel.endpoint
#print axioms MAKH.Accel.endpoint
assert_no_sorry MAKH.Accel.geom_read
#print axioms MAKH.Accel.geom_read
assert_no_sorry MAKH.Accel.actual
#print axioms MAKH.Accel.actual

-- AccelAverage
assert_no_sorry MAKH.Accel.averaged
#print axioms MAKH.Accel.averaged

-- AccelBound
assert_no_sorry MAKH.Accel.mixed_taylor
#print axioms MAKH.Accel.mixed_taylor

-- AccelCancel
assert_no_sorry MAKH.Accel.transfer_quadratic
#print axioms MAKH.Accel.transfer_quadratic

-- AccelCost
assert_no_sorry MAKH.Accel.tilted_mean
#print axioms MAKH.Accel.tilted_mean
assert_no_sorry MAKH.Accel.tilted_cost
#print axioms MAKH.Accel.tilted_cost

-- AccelDifferential
assert_no_sorry MAKH.Accel.endpoint_smooth
#print axioms MAKH.Accel.endpoint_smooth
assert_no_sorry MAKH.Accel.dphi_family
#print axioms MAKH.Accel.dphi_family

-- AccelEndpoint
assert_no_sorry MAKH.Accel.path_identity
#print axioms MAKH.Accel.path_identity
assert_no_sorry MAKH.Accel.endpoint_second
#print axioms MAKH.Accel.endpoint_second
assert_no_sorry MAKH.Accel.scalar_acceleration
#print axioms MAKH.Accel.scalar_acceleration

-- AccelEuler
assert_no_sorry MAKH.Accel.vertical_first
#print axioms MAKH.Accel.vertical_first

-- AccelExp
assert_no_sorry MAKH.Accel.geom
#print axioms MAKH.Accel.geom
assert_no_sorry MAKH.Accel.geom_smooth
#print axioms MAKH.Accel.geom_smooth
assert_no_sorry MAKH.Accel.exp_smooth
#print axioms MAKH.Accel.exp_smooth
assert_no_sorry MAKH.Accel.geom_zero
#print axioms MAKH.Accel.geom_zero
assert_no_sorry MAKH.Accel.exp_zero_smooth
#print axioms MAKH.Accel.exp_zero_smooth
assert_no_sorry MAKH.Accel.geodesic_jet
#print axioms MAKH.Accel.geodesic_jet
assert_no_sorry MAKH.Accel.fiber_jet
#print axioms MAKH.Accel.fiber_jet
assert_no_sorry MAKH.Accel.exp_derivative
#print axioms MAKH.Accel.exp_derivative
assert_no_sorry MAKH.Accel.acceleration_zero
#print axioms MAKH.Accel.acceleration_zero

-- AccelExpansion
assert_no_sorry MAKH.Accel.Expansion
#print axioms MAKH.Accel.Expansion
assert_no_sorry MAKH.Accel.expansion_local
#print axioms MAKH.Accel.expansion_local
assert_no_sorry MAKH.Accel.Expansion.mono
#print axioms MAKH.Accel.Expansion.mono
assert_no_sorry MAKH.Accel.expansion_uniform
#print axioms MAKH.Accel.expansion_uniform

-- AccelFamily
assert_no_sorry MAKH.Accel.field_cont
#print axioms MAKH.Accel.field_cont

-- AccelGauge
assert_no_sorry MAKH.Accel.gauge
#print axioms MAKH.Accel.gauge
assert_no_sorry MAKH.Accel.gauge_apply
#print axioms MAKH.Accel.gauge_apply
assert_no_sorry MAKH.Accel.gauge_zero
#print axioms MAKH.Accel.gauge_zero
assert_no_sorry MAKH.Accel.moving_frame_smooth
#print axioms MAKH.Accel.moving_frame_smooth
assert_no_sorry MAKH.Accel.gauge_inner
#print axioms MAKH.Accel.gauge_inner
assert_no_sorry MAKH.Accel.gauge_smooth
#print axioms MAKH.Accel.gauge_smooth

-- AccelGaugeJet
assert_no_sorry MAKH.Accel.tilt
#print axioms MAKH.Accel.tilt
assert_no_sorry MAKH.Accel.extra
#print axioms MAKH.Accel.extra
assert_no_sorry MAKH.Accel.orthogonal_jet
#print axioms MAKH.Accel.orthogonal_jet
assert_no_sorry MAKH.Accel.tilted_jet
#print axioms MAKH.Accel.tilted_jet

-- AccelGradient
assert_no_sorry MAKH.Accel.dphi_change
#print axioms MAKH.Accel.dphi_change

-- AccelIntegrated
assert_no_sorry MAKH.Accel.second_cont
#print axioms MAKH.Accel.second_cont
assert_no_sorry MAKH.Accel.integrated
#print axioms MAKH.Accel.integrated

-- AccelJet
assert_no_sorry MAKH.Accel.second_chain
#print axioms MAKH.Accel.second_chain
assert_no_sorry MAKH.Accel.first
#print axioms MAKH.Accel.first
assert_no_sorry MAKH.Accel.second
#print axioms MAKH.Accel.second
assert_no_sorry MAKH.Accel.form
#print axioms MAKH.Accel.form
assert_no_sorry MAKH.Accel.form_smooth
#print axioms MAKH.Accel.form_smooth
assert_no_sorry MAKH.Accel.form_zero
#print axioms MAKH.Accel.form_zero

-- AccelLocal
assert_no_sorry MAKH.Accel.in_chart
#print axioms MAKH.Accel.in_chart

-- AccelMove
assert_no_sorry MAKH.Accel.data
#print axioms MAKH.Accel.data
assert_no_sorry MAKH.Accel.path_jet
#print axioms MAKH.Accel.path_jet

-- AccelOrbit
assert_no_sorry MAKH.Accel.Radial
#print axioms MAKH.Accel.Radial
assert_no_sorry MAKH.Accel.radial_exists
#print axioms MAKH.Accel.radial_exists
assert_no_sorry MAKH.Accel.radial_coords
#print axioms MAKH.Accel.radial_coords

-- AccelParallel
assert_no_sorry MAKH.Accel.ChartBound
#print axioms MAKH.Accel.ChartBound
assert_no_sorry MAKH.Accel.chart_bound
#print axioms MAKH.Accel.chart_bound
assert_no_sorry MAKH.Accel.reverse_bound
#print axioms MAKH.Accel.reverse_bound
assert_no_sorry MAKH.Accel.coord_transport
#print axioms MAKH.Accel.coord_transport

-- AccelQ
assert_no_sorry MAKH.Accel.radial_Q
#print axioms MAKH.Accel.radial_Q

-- AccelRadial
assert_no_sorry MAKH.Accel.radial_hessian
#print axioms MAKH.Accel.radial_hessian

-- AccelRead
assert_no_sorry MAKH.Accel.coeff
#print axioms MAKH.Accel.coeff
assert_no_sorry MAKH.Accel.coeff_smooth
#print axioms MAKH.Accel.coeff_smooth
assert_no_sorry MAKH.Accel.coeff_comm
#print axioms MAKH.Accel.coeff_comm
assert_no_sorry MAKH.Accel.read_acceleration
#print axioms MAKH.Accel.read_acceleration

-- AccelResult
assert_no_sorry MAKH.Accel.radial_comparison
#print axioms MAKH.Accel.radial_comparison

-- AccelSlope
assert_no_sorry MAKH.Accel.radial_norm
#print axioms MAKH.Accel.radial_norm
assert_no_sorry MAKH.Accel.gauge_norm
#print axioms MAKH.Accel.gauge_norm
assert_no_sorry MAKH.Accel.gauge_slope
#print axioms MAKH.Accel.gauge_slope
