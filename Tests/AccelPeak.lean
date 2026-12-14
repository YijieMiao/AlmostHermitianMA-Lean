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


open MAKH.OrbitCenter (base)
open MAKH.Paired (matVal)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
set_option synthInstance.maxSize 4096

variable [ConnectedSpace M]
open MAKH.TwoPoint

example (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ B C₀ A G M₀ : ℝ, 0 < B ∧ 0 < C₀ ∧ 8*C₀+4 < B ∧ 0 < A ∧ 0 < G ∧ 0 < M₀ ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun t => t * deriv θ t) (𝓝[>] 0) (𝓝 0) ∧
    ∃ a d ρ C H₀ G₁ : ℝ, 0 < a ∧ 0 < d ∧ 0 < ρ ∧ 0 < C ∧ 0 < H₀ ∧ 0 ≤ G₁ ∧
    ∀ η : ℝ, 0 < η → ∃ k : ℝ, 0 < k ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
    (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
    let w := fun y => profilePhi a d (φ y)
    let W := fun x => Real.exp (w x)
    let K := sSup (hessianValues (I:=I₀) φ W)
    let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
    IsGreatest (hessianValues (I:=I₀) φ W) K ∧
    (∀ y, φ y ∈ Icc (-M₀) 0 ∧ ‖mvfderiv I₀ φ y‖ ≤ G ∧ ‖mfderiv I₀ 𝓘(ℝ) φ y‖ ≤ G) ∧
    (k < K → K/2 < m ∧ m ≤ 2*C₀*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
    ProfileMaximum (I:=I₀) φ W θ K B ρ C₀ G₁ ∧ 16*G₁ ≤ K*ρ*√(1/3) ∧
    (∀ y (v : TangentSpace I₀ y), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I₀ φ W y) v‖ ≤ C₀*K) ∧
    ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
    (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
    0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
    let r := √(cost intervalLaw id B u)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    let L := m * W x * Real.exp (-gaugeI θ r)
    let s := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    0 < r ∧ r < η ∧ 8*r ≤ ρ ∧ 4*r ≤ R ∧ r ≤ 4*G₁/K ∧
    1 ≤ p ∧ 1 ≤ p*Real.exp (-gaugeI θ r) ∧ |r*deriv θ r| ≤ 1 ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧ L*r ≤ 4*G₁ ∧
    (∀ y : M, dist x y ≤ 8*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) ∧
    (∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G₁ ∧
      ‖Jet.d2 (base (I:=I₀) φ x) v‖ ≤ 2*(2*C₀)*L) ∧
    ∃ h : ℝ → TangentSpace I₀ x, h =ᵐ[intervalLaw] u ∧
    (∀ z ∈ S₀, ContDiffAt ℝ ∞ h z ∧ ‖h z‖ ≤ 4*r ∧ ‖deriv h z‖ ≤ 4*r) ∧
    (∫ z,h z ∂intervalLaw) = 0 ∧ cost intervalLaw id B h = r^2 ∧
    paperRatio (I:=I₀) φ W θ B x h = m ∧
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    IsLinearMap ℝ H ∧
    (∀ X, ContinuousOn (H X) S₀ ∧ (∫ z,H X z ∂intervalLaw) = 0 ∧
      ∀ z ∈ S₀, ‖H X z‖ ≤ H₀*r*‖X‖) ∧
    ∃ T : ∀ z, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x (h z)),
    (∀ z ∈ S₀, ∀ X, J (riemannianExp I₀ M x (h z)) (T z X) = T z (J x X)) ∧
    ∀ P₀ : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P₀ Z)) →
    let Q := radialValue x φ w B r p q L h H P₀
    (∀ X, 0 ≤ Q X) ∧
    ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A₀ N : Matrix (Fin n) (Fin n) ℂ),
      (∀ X, f (J x X) = Complex.I • f X) ∧ (∀ X, matVal 1 (f X) = ‖X‖^2) ∧
      A₀.PosDef ∧ (∀ X, 2*matVal A₀ (f X) = projected J φ x X) ∧
      (∀ X, 2*matVal N (f X) =
        ∫ z,projected J φ (riemannianExp I₀ M x (h z)) (T z X) ∂intervalLaw) ∧
      (∃ W : ℝ → Matrix (Fin n) (Fin n) ℂ, ContinuousOn W S₀ ∧ N = (∫ z,W z ∂intervalLaw) ∧
        ∀ z ∈ S₀, ∀ X, 2*matVal (W z) (f X) =
          projected J φ (riemannianExp I₀ M x (h z)) (T z X)) ∧
      (∀ X, ‖X‖ = 1 → 0 ≤ Q X + Q (J x X) ∧
        Q X + Q (J x X) ≤ 2*matVal (s • A₀ - N) (f X)) ∧
      N.PosDef ∧ N ≤ s • A₀ ∧
      0 ≤ Real.log ((s • A₀).det.re / N.det.re) ∧
      Real.log ((s • A₀).det.re / N.det.re) ≤ C*(L*r^2+Ω r+r)) :=
  MAKH.Profile.lemma_3_3 hdim hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F

assert_no_sorry MAKH.Profile.lemma_3_3
#print axioms MAKH.Profile.lemma_3_3
