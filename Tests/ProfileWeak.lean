module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section

open Set Filter Topology Metric TopologicalSpace InnerProductSpace
namespace MAKH.Profile

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

example [CompleteSpace H] (u : ℕ → H) (B : ℝ)
    (hb : ∀ i, ‖u i‖ ≤ B) {s : Set H} (hs : IsClosed s) (hc : Convex ℝ s)
    (hu : ∀ i, u i ∈ s) :
    ∃ v ∈ s, ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v)) :=
  MAKH.Profile.weak_subsequence u B hb hs hc hu

assert_no_sorry MAKH.Profile.weak_subsequence
#print axioms MAKH.Profile.weak_subsequence

end MAKH.Profile
