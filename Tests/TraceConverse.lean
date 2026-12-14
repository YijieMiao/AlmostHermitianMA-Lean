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

example (hd : finrank ℝ E = 2 * n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hc : IsPositiveForm J χ)
    (hm : ∀ x (u v : TangentSpace I₀ x), ωg x u (J x v) = inner ℝ u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u t : M → ℝ) (H : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 u →
      TraceDensity n hw hc u t → 0 ≤ H →
      (∀ p (v w : TangentSpace I₀ p), |hessian I₀ u p v w| ≤ H * ‖v‖ * ‖w‖) →
      ∀ p, |t p| ≤ C * (1 + H) :=
  trace_converse hd hj hw hc hm

example (hd : finrank ℝ E = 2 * n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hc : IsPositiveForm J χ)
    (hm : ∀ x (v w : TangentSpace I₀ x), ωg x v (J x w) = inner ℝ v w)
    {K : ℝ} (hk : 0 ≤ K) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hc u F b →
      (∀ p (v w : TangentSpace I₀ p), |hessian I₀ u p v w| ≤ K * ‖v‖ * ‖w‖) →
      ∃! t, TraceDensity n hw hc u t ∧ (∀ p, 0 ≤ t p) ∧ (⨆ p, t p) ≤ T₀ :=
  uniform_trace_converse hd hj hw hc hm hk
