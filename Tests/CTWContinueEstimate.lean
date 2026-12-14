module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

example (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x : X, ‖ι x‖ ≤ ε * ‖x‖ + C * ‖ev (ι x)‖)
    (he : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * (‖L x‖ + ‖ev (ι x)‖))
    (s : ℝ) (hs : 0 < s) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖) :=
  shifted_estimate ev ι L hint he s hs

end MAKH.CTW
