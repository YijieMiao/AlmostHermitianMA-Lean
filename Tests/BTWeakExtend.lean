module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example {K : Set E} (hK : IsCompact K) {d a b : E → ℝ}
    (hd : ContinuousOn d K) (hp : ∀ x ∈ K, 0 ≤ d x)
    (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    {C ε : ℝ} (hε : 0 ≤ ε) (hC : (∫ x in K, d x) ≤ C)
    (h : ∀ x ∈ K, |a x - b x| ≤ ε) :
    |(∫ x in K, a x * d x) - (∫ x in K, b x * d x)| ≤ ε * C :=
  test_bound hK hd hp ha hb hε hC h

example {K : Set E} (hK : IsCompact K)
    {d d' : ℕ → E → ℝ} (hd : ∀ j, ContinuousOn (d j) K)
    (hd' : ∀ j, ContinuousOn (d' j) K)
    (hp : ∀ j, ∀ x ∈ K, 0 ≤ d j x) (hp' : ∀ j, ∀ x ∈ K, 0 ≤ d' j x)
    {C : ℝ} (hc : 0 < C) (hb : ∀ j, (∫ x in K, d j x) ≤ C)
    (hb' : ∀ j, (∫ x in K, d' j x) ≤ C)
    (ht : ∀ q : E → ℝ, SmoothPSH J q K →
      Tendsto (fun j => (∫ x in K, q x*d j x) - ∫ x in K, q x*d' j x) atTop (𝓝 0))
    (hg : Continuous f) :
    Tendsto (fun j => (∫ x in K, f x*d j x) - ∫ x in K, f x*d' j x) atTop (𝓝 0) :=
  same_tests hK hd hd' hp hp' hc hb hb' ht hg

end MAKH.BT
