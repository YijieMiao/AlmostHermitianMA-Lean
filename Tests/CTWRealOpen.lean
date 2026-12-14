module
import MAKH
open Set Metric Filter Topology

namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

example (P : X → Prop) (Q : Y → Prop)
    (hp : P 0) (hadd : ∀ x z, P x → P z → P (x + z))
    (hsub : ∀ y w, Q y → Q w → Q (y - w))
    (A : X → Y) (N : X →L[ℝ] Y) (h0 : A 0 = 0)
    (hd : HasStrictFDerivAt A N 0)
    (ha : ∀ᶠ x in 𝓝 (0:X), P x → Q (A x))
    (hi : ∃ K : ℝ, 0 < K ∧ ∀ y, Q y → ∃ x, P x ∧ N x = y ∧ ‖x‖ ≤ K*‖y‖)
    {U : Set X} (hu : U ∈ 𝓝 (0:X)) :
    ∀ᶠ y in 𝓝 (0:Y), Q y → ∃ x ∈ U, A x = y :=
  open_on_class P Q hp hadd hsub A N h0 hd ha hi hu

end MAKH.CTW
