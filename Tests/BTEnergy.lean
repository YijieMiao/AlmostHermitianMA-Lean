module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example {w d : ℕ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K)
    (hd : ∀ j, ContinuousOn (d j) K)
    (hpos : ∀ j, ∀ x ∈ K, 0 ≤ d j x) (ha : ∀ x ∈ K, Antitone (fun j => w j x))
    {B : ℝ} (hb : ∀ j, ∀ x ∈ K, |w j x| ≤ B)
    (hm : ∀ j k, j ≤ k →
      (∫ x in K, d j x) = (∫ x in K, d k x) ∧
      (∫ x in K, (w j x - w k x) * d k x) ≤ (∫ x in K, w j x * d j x) -
        (∫ x in K, w k x * d k x)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j k, j ≤ k → ∀ S ⊆ K, MeasurableSet S →
      (∫ x in S, (w j x - w k x) * d k x) ≤ e j :=
  energy_cost hK hw hd hpos ha hb hm

end MAKH.BT
