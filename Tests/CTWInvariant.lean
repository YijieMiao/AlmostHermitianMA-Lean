module

import MAKH

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace

namespace MAKH.CTW
open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ (v : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw v (fun p ↦ y p + c) :=
  nonhom hd hJ hw y hy

variable [MeasurableSpace M] [BorelSpace M]

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) :
    ∃! μ : Measure M, IsProbabilityMeasure μ ∧
      ∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0 :=
  unique_invariant hd hJ hw

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧
      (∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u →
        Continuous f → Canonical n hw u f → ∫ p, f p ∂μ = 0) ∧
      ∀ (ν : Measure M) [IsProbabilityMeasure ν] (y : C(M,ℝ)), ContMDiff I₀ 𝓘(ℝ) ∞ y →
        (∃! z : C^∞⟮I₀,M; ℝ⟯ × ℝ,
          Canonical n hw z.1 (fun p ↦ y p + z.2) ∧ (∫ p, z.1 p ∂ν) = 0) ∧
        (∀ (u : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw u (fun p ↦ y p + c) →
          c = -(∫ p, y p ∂μ)) ∧
        ((∃! u : C^∞⟮I₀,M; ℝ⟯, Canonical n hw u y ∧ (∫ p, u p ∂ν) = 0) ↔
          (∫ p, y p ∂μ) = 0) :=
  smooth_nonhom hd hJ hw

end MAKH.CTW
