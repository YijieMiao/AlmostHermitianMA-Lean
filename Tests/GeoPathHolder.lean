module
import MAKH

open MAKH MAKH.AH MAKH.Intrinsic MAKH.TwoPoint Bundle Module Set Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ,E)

example [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    (R A : ℝ) (Ω : ℝ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      (⨆ x, |φ x|) + (⨆ x, ⨆ y, |φ x - φ y| / √(dist x y)) ≤ C :=
  holder_norm hd hn hj hw hχ hg R A Ω
