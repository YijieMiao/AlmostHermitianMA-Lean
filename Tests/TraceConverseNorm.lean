module

import MAKH

open MAKH MAKH.TwoPoint MAKH.AH Module TauCeti.Manifold Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

example (u : M → ℝ) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) {H : ℝ} (hH : 0 ≤ H) :
    hessianSup (E:=E) u ≤ H ↔
      ∀ p (X Y : TangentSpace I₀ p), |hessian I₀ u p X Y| ≤ H * ‖X‖ * ‖Y‖ :=
  hessianSup_le_iff hu hH

example [NeZero (finrank ℝ E)] (u : M → ℝ) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    ∃ (p : M) (X : TangentSpace I₀ p), ‖X‖ = 1 ∧ |hessian I₀ u p X X| = hessianSup (E:=E) u :=
  hessianSup_attained hu

example (hd : finrank ℝ E = 2 * n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hc : IsPositiveForm J χ)
    (hm : ∀ x (v w : TangentSpace I₀ x), ωg x v (J x w) = inner ℝ v w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ),
      solution n hw hc φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      ∃! t, TraceDensity n hw hc φ t ∧ (∀ p, 0 ≤ t p) ∧
        (⨆ p, t p) ≤ C * (1 + hessianSup (E:=E) φ) :=
  trace_converse_sup hd hj hw hc hm
