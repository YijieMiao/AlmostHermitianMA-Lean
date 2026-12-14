module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

example {m : ℕ} (hf : Reg α U k f) (ha : α ≤ 1) (ho : IsOpen U)
    (hle : m ≤ k) : Reg α U m f :=
  Reg.shrink hf ha ho hle

example (ho : IsOpen U) (hu : ContDiffOn ℝ 2 f U)
    (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ f))) : Reg α U 2 f :=
  reg_two ho hu hH

example {z : V → Z} {u : V → ℝ} (hz : Reg α U (k+1) z)
    (hu : Reg α U (k+2) u) (ha : α ≤ 1) (ho : IsOpen U) (v : V) :
    Reg α U k (Boot.params z u v) :=
  Reg.params hz hu ha ho v

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

example (ha : α ≤ 1) (hfirst : FirstStep V α) (ho : IsOpen U)
    {z : V → Z} {u : V → ℝ} (F : Data V Z → ℝ) (hz : Reg α U 1 z) (hu : Reg α U 2 u)
    (hzero : ∀ x ∈ U, F (state z u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) :
    Reg α U 3 u :=
  base_step ha hfirst ho F hz hu hzero hs he

end MAKH.Boot
