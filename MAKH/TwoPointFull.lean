module

public import MAKH.TwoPointWithMetric
public import MAKH.GeoPathChi

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.AH MAKH.Intrinsic

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

/-- Proposition 2.3. Uniform Hölder, differential and trace-mass estimates.
The balls are defined by the original metric, while the volume is that
of the metric χ(·, J·) reconstructed from the second positive form. -/
theorem proposition_2_3 (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (R A : ℝ) (Ω : ℝ → ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (⨆ x, |φ x|) + (⨆ x, ⨆ y, |φ x - φ y| / √(dist x y)) ≤ C) ∧
    (DiniAt Ω R 1 → ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
      ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ C) ∧
        (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖) ≤ C ∧
        ∃ τ : M → ℝ, TraceDensity n hw hχ φ τ ∧ Integrable τ (metricVolume (GeoPath.chiMetric hj hχ)) ∧
          ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ S →
            (∫ y in ball x r, τ y ∂metricVolume (GeoPath.chiMetric hj hχ)) ≤ C*r^(2*n-1)) := by
  exact estimates_with_metric hd hn hj hw hχ hg (GeoPath.chiMetric hj hχ)
    (fun _ _ _ => rfl) R A Ω

end MAKH.TwoPoint
