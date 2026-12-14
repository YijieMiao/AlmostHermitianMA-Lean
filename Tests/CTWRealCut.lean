module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

omit [CompactSpace M] in
example {f : M → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, |f x - f y| ≤ C * dist x y ^ (α:ℝ)) : MemHolder α f :=
  of_modulus hc h

example {p : M} {r : ℝ} (hr : 0 < r) (ha' : α ≤ 1)
    {f : M → ℝ} {C : ℝ≥0} (h : HolderOnWith C α f (ball p (2*r))) :
    MemHolder α (fun q => min (max (2*r-dist q p) 0) r * f q) :=
  cut_mem hr ha' h

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
example (ha : 0 < α) (ha' : α ≤ 1) {s : Set M} (f : X → M → ℝ)
    (hp : ∀ x, ∃ C, HolderOnWith C α (f x) s)
    (h : ∀ q ∈ s, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x q)
    {p : M} {r : ℝ} (hr : 0 < r) (hs : ball p (2*r) ⊆ s) :
    ∃ L : X →L[ℝ] (space M α), ∀ x q, q ∈ ball p r → ev M α (L x) q = f x q :=
  localized ha ha' f hp h hr hs

end MAKH.CTW.HSpace
