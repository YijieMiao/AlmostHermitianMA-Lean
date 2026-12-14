module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

open scoped Manifold
open Bundle MAKH.Chart MAKH.AH MAKH.Intrinsic MAKH.Mollify
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
example (hd : ChartDistance E M) (ha : α ≤ 1) (S : X →L[ℝ] C(M,ℝ))
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x)) :
    ∃ L : X →L[ℝ] (space M α), ∀ x, ev M α (L x) = S x :=
  include_c2 hd ha S hu

end MAKH.CTW.HSpace
