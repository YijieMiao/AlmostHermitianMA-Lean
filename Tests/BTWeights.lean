module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

example {x y q B Q : ℝ} (hle : y ≤ x) (hx : |x| ≤ B)
    (hy : |y| ≤ B) (hq : |q| ≤ Q) :
    (max (x-q) 0)^2 ≤ (max (y-q) 0)^2 + (2*(B+Q))*(x-y) :=
  weight_diff hle hx hy hq

example {w : ℕ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K)
    {B : ℝ} (hb : ∀ j, ∀ x ∈ K, |w j x| ≤ B)
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hq : ContinuousOn q K) (hf : ContinuousOn f K) :
    Tendsto (fun j => ∫ x in K, (max (w j x - q x) 0)^2 * f x) atTop
      (𝓝 (∫ x in K, (max (u x - q x) 0)^2 * f x)) :=
  weights_tendsto hK hw hb ht hq hf

example {w s d : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ContinuousOn w K) (hs : ContinuousOn s K) (hq : ContinuousOn q K)
    (hd : ContinuousOn d K) (hpos : ∀ x ∈ K, 0 ≤ d x)
    {B Q C : ℝ} (hC : 0 ≤ 2*(B+Q)) (hb : ∀ x ∈ K, |w x| ≤ B)
    (hb' : ∀ x ∈ K, |s x| ≤ B) (hQ : ∀ x ∈ K, |q x| ≤ Q) (hle : ∀ x ∈ K, s x ≤ w x)
    (he : (∫ x in K, (w x - s x)*d x) ≤ C) :
    (∫ x in K, (max (w x-q x) 0)^2*d x) ≤
      (∫ x in K, (max (s x-q x) 0)^2*d x) + 2*(B+Q)*C :=
  weight_cost hK hw hs hq hd hpos hC hb hb' hQ hle he

end MAKH.BT
