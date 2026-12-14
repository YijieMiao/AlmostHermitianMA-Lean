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

example :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {F : M → ℝ} {Ω : ℝ → ℝ} {R r : ℝ},
      IsDataModulus F Ω R → 0 < r → r < ρ → 4*r ≤ R →
      IsDataModulus F (fun t => 4*Ω (t/4)) (4*r) :=
  MAKH.Accel.quarter_modulus (E:=E) (M:=M)

assert_no_sorry MAKH.Accel.quarter_modulus
#print axioms MAKH.Accel.quarter_modulus

example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}
    {ξ : V →L[ℝ] ℝ} {h : ℝ → V} {p G N r : ℝ}
    (hj : ∀ X, ‖j X‖ = ‖X‖) (hG : ‖ξ‖ ≤ G) (hN : ∀ v, ‖d v‖ ≤ N*‖v‖)
    (hN' : 0 ≤ N) (hp : 1 ≤ p) (hh : ContinuousOn h S₀)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hb : ∀ z ∈ S₀, ‖h z‖ ≤ 4*r) :
    let H := Paired.chosen j d ξ p h
    IsLinearMap ℝ H ∧ ∀ X, ContinuousOn (H X) S₀ ∧ (∫ z,H X z ∂intervalLaw) = 0 ∧
      ∀ z ∈ S₀, ‖H X z‖ ≤ (4*(2*G+N/2))*r*‖X‖ :=
  MAKH.Accel.real_assignment hj hG hN hN' hp hh hz hb

assert_no_sorry MAKH.Accel.real_assignment
#print axioms MAKH.Accel.real_assignment

example :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {φ w : M → ℝ} {x : M} {h : ℝ → TangentSpace I₀ x}
      {r R ρ B m : ℝ} {θ : ℝ → ℝ},
    ContMDiff I₀ 𝓘(ℝ) ∞ φ → ContMDiff I₀ 𝓘(ℝ) ∞ w →
    ContinuousOn h S₀ → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) → (∫ z,h z ∂intervalLaw) = 0 →
    r ∈ Ioo 0 R → 8*r ≤ δ → 8*r ≤ ρ →
    cost intervalLaw id B h = r^2 → ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ →
    IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m →
    ∀ P : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P Z)) →
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    ∀ X : TangentSpace I₀ x,
      let g := fun z => deriv (φ ∘ endpoint x X (P X) (h z) 0) 0
      ContinuousOn g S₀ ∧ (∫ z,g z ∂intervalLaw) - mvfderiv I₀ φ x X = L*r^2 * ξ X ∧
      ∀ H : TangentSpace I₀ x → ℝ → TangentSpace I₀ x,
        ContinuousOn (H X) S₀ → (∫ z,H X z ∂intervalLaw) = 0 →
        0 ≤ radialValue x φ w B r p q L h H P X :=
  MAKH.Accel.stationary (E:=E) (M:=M)

assert_no_sorry MAKH.Accel.stationary
#print axioms MAKH.Accel.stationary

example (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {G Λ : ℝ} (hG : 0 ≤ G) (hΛ : 0 ≤ Λ) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧
    ∀ {φ F : M → ℝ} {b r R L s : ℝ} {Ω : ℝ → ℝ},
    solution n hw hχ φ F b → IsDataModulus F Ω R → 0 < r → r < ρ → 4*r ≤ R →
    0 ≤ L → 0 < s → s-1 ≤ Λ*(L*r^2) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h S₀ →
    (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
      (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
    (∀ z ∈ S₀, MAKH.GeoPath.Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
    (∀ z ∈ S₀, ∀ X, ‖U z X‖ = ‖X‖ ∧
      J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) →
    (∀ X, ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (U z X)⟩ :
      TangentBundle I₀ M)) S₀) →
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p → ‖ξ‖ ≤ G →
    ∀ Q : TangentSpace I₀ x → ℝ, (∀ X, ‖X‖ = 1 → 0 ≤ Q X ∧
      Q X ≤ s * projected J φ x X - ∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw) →
    ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ))
      (A N : Matrix (Fin n) (Fin n) ℂ),
      (∀ X, f (J x X) = Complex.I • f X) ∧ (∀ X, matVal 1 (f X) = ‖X‖^2) ∧ A.PosDef ∧
      (∀ X, 2*matVal A (f X) = projected J φ x X) ∧
      (∀ X, 2*matVal N (f X) = ∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw) ∧
      (∃ W : ℝ → Matrix (Fin n) (Fin n) ℂ, ContinuousOn W S₀ ∧ N = (∫ z,W z ∂intervalLaw) ∧
        ∀ z ∈ S₀, ∀ X, 2*matVal (W z) (f X) = endProjected J φ x h P U ξ p z X) ∧
      (∀ X, ‖X‖ = 1 → 0 ≤ Q X ∧ Q X ≤ 2*matVal (s • A - N) (f X)) ∧
      N.PosDef ∧ N ≤ s • A ∧
      0 ≤ Real.log ((s • A).det.re / N.det.re) ∧
      Real.log ((s • A).det.re / N.det.re) ≤ K*(L*r^2+Ω r+r) :=
  MAKH.Accel.projected_gap hd hj hw hχ hg hG hΛ

assert_no_sorry MAKH.Accel.projected_gap
#print axioms MAKH.Accel.projected_gap

example {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ {r L t : ℝ}, 0 < r → r < δ → K ≤ L → 0 ≤ t → t ≤ 2*G →
      r*G ≤ 1 ∧ 1 ≤ L ∧ t*(4*r) ≤ 1 ∧ t^2 ≤ L ∧ H*(r+L⁻¹)*t^2 ≤ 1 :=
  MAKH.Accel.scales hH hG

assert_no_sorry MAKH.Accel.scales
#print axioms MAKH.Accel.scales

example {x : M} {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {G a d M₀ : ℝ} (ha : 0 < a) (hd : 0 < d) (h₀ : -M₀ ≤ φ x)
    (hg : ‖mvfderiv I₀ φ x‖ ≤ G) :
    let ξ := fderiv ℝ (base (I:=I₀) (fun y => profilePhi a d (φ y)) x) 0
    let Λ := a * Real.exp (d*M₀)
    a * Real.exp (-d*φ x) ≤ Λ ∧ ‖ξ‖ ≤ Λ*G :=
  MAKH.Accel.weight_bounds hφ ha hd h₀ hg

assert_no_sorry MAKH.Accel.weight_bounds
#print axioms MAKH.Accel.weight_bounds

example (hdim : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ M₀ : ℝ, ∃ δ k C H₀ : ℝ,
    0 < δ ∧ 0 < k ∧ 0 < C ∧ 0 < H₀ ∧
    ∀ {φ F : M → ℝ} {b m r ρ R R₀ : ℝ} {Ω θ : ℝ → ℝ},
    solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → IsDataModulus F Ω R₀ →
    (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), -M₀ ≤ φ x → φ x ≤ 0 →
    ContinuousOn h S₀ → (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    cost intervalLaw id B h = r^2 → r ∈ Ioo 0 R → 4*r ≤ R₀ → r < δ → 8*r ≤ ρ →
    ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ → IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    0 ≤ θ r → 1 ≤ 2-θ r → |r * deriv θ r| ≤ 1 →
    let w := fun y => profilePhi a d (φ y)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let s := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m → k ≤ L →
    (∀ y : M, dist x y ≤ 4*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) →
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
      Real.log ((s • A₀).det.re / N.det.re) ≤ C*(L*r^2+Ω r+r) :=
  MAKH.Accel.geometry hdim hj hw hχ hm hA hG hB

assert_no_sorry MAKH.Accel.geometry
#print axioms MAKH.Accel.geometry
