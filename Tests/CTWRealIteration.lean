module
import MAKH
open Set Metric Filter Topology

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [CompleteSpace X]
  [NormedAddCommGroup Y]

example (P : X → Prop) (hp : P 0)
    (A : X → Y) (h0 : A 0 = 0) (y : Y) {K r : ℝ} (hK : 0 < K)
    (hs : 2*K*‖y‖ ≤ r) (hc : ContinuousOn A (closedBall 0 r))
    (hstep : ∀ x, P x → ‖x‖ + 2*K*‖A x - y‖ ≤ r → ∃ z, P z ∧
      ‖z - x‖ ≤ K * ‖A x - y‖ ∧ ‖A z - y‖ ≤ ‖A x - y‖ / 2) :
    ∃ x ∈ closedBall (0 : X) r, A x = y :=
  iterate_residual P hp A h0 y hK hs hc hstep

end MAKH.CTW
