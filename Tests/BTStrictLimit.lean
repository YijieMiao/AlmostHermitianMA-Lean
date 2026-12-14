module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

example {K : Set E} {w : ℕ → E → ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K) (hq : ContinuousOn q K)
    (hm : ∀ x ∈ K, Antitone (fun j => w j x))
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hle : ∀ x ∈ K, u x ≤ q x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, w j x ≤ q x + ε :=
  eventually_below hK hw hq hm ht hle hε

example {K : Set E} (hK : IsCompact K) {d : ℕ → E → ℝ}
    (hd : ∀ j, ContinuousOn (d j) K) (hp : ∀ j, ∀ x ∈ K, 0 ≤ d j x)
    (hm : ∀ j, (∫ x in K, d j x) = ∫ x in K, d 0 x)
    (hq : ContinuousOn q K) :
    BddBelow (range fun j => ∫ x in K, q x*d j x) :=
  tests_bddBelow hK hd hp hm hq

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

example {K : Set E} {w b : ℕ → E → ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K) (hb : ∀ j, ContinuousOn (b j) K)
    (hm : ∀ x ∈ K, Antitone (fun j => w j x))
    (hm' : ∀ x ∈ K, Antitone (fun j => b j x))
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (ht' : ∀ x ∈ K, Tendsto (fun j => b j x) atTop (𝓝 (u x)))
    {A : ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hA : BddBelow (range A)) (hB : ∀ j, ContinuousAt (B j) 0)
    (hle : ∀ j k, ∀ ε ∈ Icc (0:ℝ) 1, (∀ x ∈ K, w k x ≤ b j x + ε) → A k ≤ B j ε) :
    (⨅ k, A k) ≤ ⨅ j, B j 0 :=
  inf_test_le hK hw hb hm hm' ht ht' hA hB hle

end MAKH.BT
