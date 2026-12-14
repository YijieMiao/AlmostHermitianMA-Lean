module

import MAKH

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
open MAKH MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

example {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (p : M)
    {z : V} (hz : z ∈ (extChartAt I₀ p).target) (X Y : V) :
    Chart.realHessian (Chart.christoffel (chartMetric p) z) (localPotential V φ p) z X Y =
      hessian I₀ φ ((extChartAt I₀ p).symm z) (chartTangent p z X) (chartTangent p z Y) :=
  chart_hessian hφ p hz X Y

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

example (p : M) {K : Set V} (hK : IsCompact K)
    (hsub : K ⊆ (extChartAt I₀ p).target) {G : ℝ} (hG : 0 ≤ G) :
    ∃ L B D : ℝ, 0 ≤ L ∧ 0 < B ∧ 0 < D ∧
    ∀ φ : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) →
    let u := localPotential V φ p
    ∀ z ∈ K, ‖fderiv ℝ u z‖ ≤ L ∧ ‖Jet.d2 u z‖ ≤ B * (1+hessianSup (E:=V) φ) ∧
      ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
        |hessian I₀ φ ((extChartAt I₀ p).symm z) X X| ≤ D * (‖Jet.d2 u z‖ + 1) :=
  compare_jets p hK hsub hG

example (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ U ∈ 𝓝 a, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ H₀ : ℝ, 0 ≤ H₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      (∀ z ∈ U, ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
        |hessian I₀ φ ((extChartAt I₀ p).symm z) X X| ≤ C₀ + hessianSup (E:=V) φ / 2) ∧
      (hessianSup (E:=V) φ ≤ H₀ → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ →
        ‖Jet.d2 (localPotential V φ p) x - Jet.d2 (localPotential V φ p) y‖ < ε) :=
  local_forward hd hn hJ hw hχ hg R A T Ω hi p a ha

example (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C :=
  global_forward hd hn hJ hw hχ hg R A T Ω hi

example (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
    ∀ p : M, ∀ K : Set V, IsCompact K → K ⊆ (chartAt V p).target →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
        ‖Jet.d2 (localPotential V φ p) x - Jet.d2 (localPotential V φ p) y‖ < ε :=
  forward hd hn hJ hw hχ hg R A T Ω hi

example (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (γ : V → M) (K : Set V) (hK : IsCompact K) (hγ : ∀ z ∈ K, ContMDiffAt I₀ I₀ 2 γ z) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
        ‖Jet.d2 (φ ∘ γ) x - Jet.d2 (φ ∘ γ) y‖ < ε :=
  pullback hd hn hJ hw hχ hg R A T Ω hi γ K hK hγ

example (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    (∀ (R A T : ℝ) (Ω : ℝ → ℝ), DiniAt Ω R 1 →
      (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → hessianSup (E:=V) φ ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ K : Set V, IsCompact K → K ⊆ e.target →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
          solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
          IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
          ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ →
          ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ < ε) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H → ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → hessianSup (E:=V) φ ≤ H →
      ∃! τ, TraceDensity n hw hχ φ τ ∧ ContMDiff I₀ 𝓘(ℝ) ∞ τ ∧ (∀ x, 0 ≤ τ x) ∧
        IsGreatest (range τ) (⨆ x, τ x) ∧ (⨆ x, τ x) ≤ C*(1+H)) :=
  MAKH.TwoPoint.lemma_4_1 hd hn hJ hw hχ hg
