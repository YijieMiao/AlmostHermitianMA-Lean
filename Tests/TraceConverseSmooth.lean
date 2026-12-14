module

import MAKH

open Bundle Set MAKH.AH MAKH.TwoPoint
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2 * n) (hj : IsComplexField J)
    {u t : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (ht : TraceDensity n hw hχ u t) : ContMDiff I₀ 𝓘(ℝ) ∞ t :=
  trace_smooth hd hj hu ht

example [CompactSpace M] [Nonempty M] (hd : Module.finrank ℝ E = 2 * n) (hj : IsComplexField J)
    {u τ : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (ht : TraceDensity n hw hχ u τ) : IsGreatest (range τ) (⨆ p, τ p) :=
  trace_sup_attained hd hj hu ht

example [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (hd : Module.finrank ℝ E = 2 * n) (hj : IsComplexField J)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∀ (u F : M → ℝ) (c : ℝ),
      solution n hw hχ u F c → ContMDiff I₀ 𝓘(ℝ) ∞ u → hessianSup (E:=E) u ≤ K →
      ∃! t, TraceDensity n hw hχ u t ∧ ContMDiff I₀ 𝓘(ℝ) ∞ t ∧ (∀ p, 0 ≤ t p) ∧
        IsGreatest (range t) (⨆ p, t p) ∧ (⨆ p, t p) ≤ C * (1 + K) :=
  lemma_4_1_converse hd hj hw hχ hg
