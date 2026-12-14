module
import MAKH
open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1400000 in

example (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    (hT : ∃ T : ℝ, ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ) (τ : M → ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → solution n hw hw φ (fun x ↦ (t:ℝ)*F x) b →
      TraceDensity n hw hw φ τ → (⨆ x, τ x) ≤ T) :
    PathModulus 2 n hw F :=
  modulus_of_path_trace hd hn hJ hw hg hF hT

end MAKH.CTW
