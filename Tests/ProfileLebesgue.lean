module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section

open Set Filter Topology MeasureTheory Metric
namespace MAKH.Profile

example {H : Type*} [NormedAddCommGroup H] {a b B : ℝ}
    {h : ℝ → H} (hm : AEStronglyMeasurable h (volume.restrict (Icc a b)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), ‖h t‖ ≤ B) :
    ∀ᵐ z : ℝ, z ∈ Ioo a b →
      Tendsto (fun r ↦ ⨍ t in closedBall z r, ‖h t - h z‖) (𝓝[>] 0) (𝓝 0) :=
  MAKH.Profile.profile_lebesgue_points hm hb

assert_no_sorry MAKH.Profile.profile_lebesgue_points
#print axioms MAKH.Profile.profile_lebesgue_points

end MAKH.Profile
