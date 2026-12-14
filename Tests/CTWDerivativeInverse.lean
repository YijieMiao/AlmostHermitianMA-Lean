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
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {hw : IsPositiveForm J ωg} (μ : Measure M) [IsProbabilityMeasure μ]
    (u : C^∞⟮I₀,M; ℝ⟯) (y : M → ℝ) {V : ℝ → M → ℝ}
    (hv : VolumePath n hw u V)
    (hdiff : ∀ p, HasDerivAt
      (fun t ↦ Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (y p) 0) :
    (∫ p, y p ∂μ) = 0 ∧ ∃ c : ℝ, Canonical n hw u (fun p ↦ y p + c) :=
  canonical_of_path hd hJ μ u y hv hdiff

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (μ ν : Measure M)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    (∃! u : C^∞⟮I₀,M; ℝ⟯, (∫ p, u p ∂ν) = 0 ∧
      ∃ V : ℝ → M → ℝ, VolumePath n hw u V ∧ ∀ p, HasDerivAt
        (fun t ↦ Real.log (V t p) - Real.log (∫ q, V t q ∂μ)) (y p) 0) ↔
      (∫ p, y p ∂μ) = 0 :=
  derivative_inverse hd hJ hw μ ν y hy

end MAKH.CTW
