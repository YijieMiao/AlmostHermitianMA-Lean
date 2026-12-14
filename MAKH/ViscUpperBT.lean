module

public import MAKH.ViscUpperContact
public import MAKH.BTComparison

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

set_option maxHeartbeats 1800000

/-- A smooth psh upper contact with a local bounded decreasing limit
has Monge–Ampère density at least the density of its weak limit. -/
theorem upper_contact (hJ : ∀ X, J (J X) = -X) (h : Approx J v z R u f)
    (hf : ContinuousOn f (closedBall z R)) (hR : 0 < R)
    (hq : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X : E, 0 ≤ Jet.d2 q y X X + Jet.d2 q y (J X) (J X))
    (hm : IsLocalMax (u-q) z) :
    f z ≤ density J v q z :=
  upper_contact_of_comparison h hf hR hq hs hm (comparison hJ h hf hR)

end MAKH.BT

