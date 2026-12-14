module

import MAKH

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
variable [CompactSpace M] [Nonempty M]

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) (p : M) :
    ∃ a D R : ℝ, 0 < a ∧ 0 < D ∧ ∀ᶠ q in 𝓝 p, ChartBound n hw hχ K a D p q R :=
  local_chart_bound hd hJ hw hχ K p

end MAKH.Abp
end
