module

import MAKH

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold

namespace MAKH.CTW
open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

example {μ ν : Measure M} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C^∞⟮I₀,M; ℝ⟯, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν :=
  eq_of_smooth_integrals h

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}

example {hw : IsPositiveForm J ωg}
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hinv : ∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
      Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0)
    (v : C^∞⟮I₀,M; ℝ⟯) (y : C(M,ℝ)) {c : ℝ}
    (hv : Canonical n hw v (fun p ↦ y p + c)) :
    c = -(∫ p, y p ∂μ) :=
  offset_of_invariance hinv v y hv

example (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ν : Measure M) [IsProbabilityMeasure ν] (v : C^∞⟮I₀,M; ℝ⟯)
    {f : M → ℝ} (hv : Canonical n hw v f) :
    ∃! u : C^∞⟮I₀,M; ℝ⟯, Canonical n hw u f ∧ (∫ p, u p ∂ν) = 0 :=
  normalize_smooth hd hJ hw ν v hv

end MAKH.CTW
