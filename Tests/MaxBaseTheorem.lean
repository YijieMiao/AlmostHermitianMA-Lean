module

import MAKH

open MeasureTheory Bundle Manifold Filter Topology Set MAKH MAKH.AH MAKH.Profile
open TauCeti.Manifold MAKH.Intrinsic
open scoped Manifold ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg χ : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (n : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ (θ : ℝ → ℝ) (R : ℝ), 0 < R → ContinuousOn θ (Ioi 0) → MonotoneOn θ (Ioc 0 R) →
      (∀ t ∈ Ioc 0 R, 0 ≤ θ t) → IntegrableOn (fun t => θ t / t) (Ioc 0 R) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t) →
    ∀ w r : ℝ, 0 < w → 0 < r →
    ∃ ρ L k : ℝ, 0 < ρ ∧ ρ ≤ r ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F W : M → ℝ) (b K : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) → ContMDiff I₀ 𝓘(ℝ) ∞ W →
      (∀ x, w ≤ W x) → (∀ x y, dist x y ≤ r → W y ≤ 2 * W x) →
      IsGreatest (tangentPeaks (I:=I₀) φ W) K → k ≤ K →
      ProfileMaximum (I:=I₀) φ W θ K B ρ C L :=
  profile_on_manifold hJ hw hχ hm n hG
