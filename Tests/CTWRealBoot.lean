module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

example (k : ℕ) (ha : α ≤ 1) (hfirst : FirstStep V α) (ho : IsOpen U)
    {z : V → Z} {u : V → ℝ} (F : Data V Z → ℝ) (hz : Reg α U (k+1) z)
    (hu : Reg α U 2 u) (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) :
    Reg α U (k+3) u :=
  gain k ha hfirst ho F hz hu hzero hs he

example (_hα : 0 < α) (hα' : α < 1) (hfirst : FirstStep V α)
    (ho : IsOpen U) (z : V → Z) (u : V → ℝ) (F : Data V Z → ℝ)
    (hz : ContDiffOn ℝ ∞ z U) (hu : ContDiffOn ℝ 2 u U)
    (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) : ContDiffOn ℝ ∞ u U :=
  smooth_of_first _hα hα' hfirst ho z u F hz hu hH hzero hs he

end MAKH.Boot
