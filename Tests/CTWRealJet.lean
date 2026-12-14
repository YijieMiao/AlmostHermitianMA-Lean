module
import MAKH
open Set Metric Filter Topology
open scoped ContDiff

namespace MAKH.CTW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

example (k : ℕ) (x : E) {r A B : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → F, (∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ closedBall x r, ‖f y‖ ≤ A) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ ≤ B) →
      ∀ m ≤ k, ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ m f y‖ ≤ C :=
  local_jet_bound k x hr hA hB

end MAKH.CTW
