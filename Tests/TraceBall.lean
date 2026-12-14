module

import MAKH

noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open MAKH MAKH.Profile

open MAKH.AH MAKH.Intrinsic MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1100000

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

example [MeasurableSpace M] [BorelSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      hessianSup (E:=E) φ ≤ C ∧
      ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ C ∧
        Integrable τ (metricVolume (GeoPath.chiMetric hj hχ)) ∧
        ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ S →
          (∫ y in ball x r, τ y ∂metricVolume (GeoPath.chiMetric hj hχ)) ≤ C*r^(2*n) :=
  MAKH.Profile.trace_ball hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      EllipticWindow J ωg κ φ :=
  MAKH.Profile.remark_3_5 hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F

