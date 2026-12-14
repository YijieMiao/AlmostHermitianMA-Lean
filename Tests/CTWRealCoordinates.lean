module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
universe uH
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type uH} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

open scoped Manifold
open Bundle MAKH.Chart MAKH.AH MAKH.Intrinsic MAKH.Mollify
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
example (hd : ChartDistance E M) (ha : 0 < α) (ha' : α ≤ 1)
    (S : X →L[ℝ] C(M,ℝ)) (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x))
    (hH : ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ x : X, ∃ C,
      HolderOnWith C α (fderiv ℝ (fderiv ℝ (localPotential E (S x) p))) U) :
    ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (S x) p
      (∀ a, ∃ T : X →L[ℝ] (space M α), ∀ x, ∀ q ∈ U,
        ev M α (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] (space M α), ∀ x, ∀ q ∈ U,
        ev M α (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b) :=
  partials hd ha ha' S hu hH

end MAKH.CTW.HSpace
