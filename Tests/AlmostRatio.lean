module
import MAKH
open MAKH.AH

open MAKH.Intrinsic MAKH.Strong MAKH.CTW MAKH.Mollify Bundle Module Set Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]



variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ∃ f : M → ℝ, (∀ p, 0 < f p ∧
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
          f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
        ∀ (Ω : ℝ → ℝ) (r₀ : ℝ), (∀ x y, dist x y ≤ r₀ → |F x - F y| ≤ Ω (dist x y)) →
          ∀ x y, dist x y ≤ r₀ →
            |Real.log (f x) - Real.log (f y)| ≤ Ω (dist x y) + C * dist x y := density_modulus hd hJ hw hχ
