module

import MAKH

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
open MAKH MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory
open scoped RealInnerProductSpace Real
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000 in
example (hdim : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ M₀ : ℝ, ∃ δ k C : ℝ,
    0 < δ ∧ 0 < k ∧ 0 < C ∧
    ∀ {φ F : M → ℝ} {b m r ρ R R₀ : ℝ} {Ω θ : ℝ → ℝ},
    solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → IsDataModulus F Ω R₀ →
    (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), -M₀ ≤ φ x → φ x ≤ 0 →
    ContinuousOn h S₀ → (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    cost intervalLaw id B h = r^2 → r ∈ Ioo 0 R → 4*r ≤ R₀ → r < δ → 8*r ≤ ρ →
    ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ → IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    0 < θ r → 1 ≤ 2-θ r → |r * deriv θ r| ≤ 1 →
    let w := fun y => profilePhi a d (φ y)
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m → k ≤ L →
    (∀ y : M, dist x y ≤ 8*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) →
    ∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
      fiberSpread e (base (I:=I₀) φ x) h ≤ C*L*√(Ω r+r) :=
  MAKH.Profile.lemma_3_4 hdim hj hw hχ hm hA hG hB
