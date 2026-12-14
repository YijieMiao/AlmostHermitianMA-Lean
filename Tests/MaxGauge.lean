module
import MAKH
import Mathlib.Util.AssertNoSorry

open MeasureTheory Set MAKH MAKH.Profile

example {θ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn θ (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ θ t)
    (hi : IntegrableOn (fun t ↦ θ t / t) (Ioc 0 R)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ ∀ r ∈ Ioc 0 η,
      θ r ≤ 1 ∧ 1 ≤ (2-θ r)*Real.exp (-gaugeI θ r) :=
  gauge_slope_window hR hm hn hi

assert_no_sorry MAKH.Profile.gauge_slope_window
#print axioms MAKH.Profile.gauge_slope_window
