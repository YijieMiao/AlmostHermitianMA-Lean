module
import MAKH
open Bundle Set Metric Filter Topology
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

example (P : X → Prop)
    (hsub : ∀ x y, P x → P y → P (x - y)) (hsm : ∀ (r : ℝ) x, P x → P (r • x))
    (N : X →L[ℝ] Y) (T : X →L[ℝ] Z) (hT : IsCompactOperator T)
    (h0 : ∀ x, N x = 0 → x = 0)
    (hest : ∃ K : ℝ, 0 < K ∧ ∀ x, P x → ‖x‖ ≤ K * (‖N x‖ + ‖T x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P x → ‖x‖ ≤ C * ‖N x‖ :=
  remove_compact_term P hsub hsm N T hT h0 hest

end MAKH.CTW
