module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

example (A : ℕ → X →L[ℝ] ℝ) {f : X → ℝ}
    (h : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (f x))) :
    ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x :=
  point_limit A h

example {s : Set E} (ho : IsOpen s) (f : X → E → ℝ)
    (hd : ∀ x, DifferentiableOn ℝ (f x) s)
    (h : ∀ y ∈ s, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x y) (a y : E) (hy : y ∈ s) :
    ∃ S : X →L[ℝ] ℝ, ∀ x, S x = fderiv ℝ (f x) y a :=
  derivative_eval ho f hd h a y hy

example (f : X → M → ℝ)
    (hc : ∀ x, Continuous (f x)) (hh : ∀ x, MemHolder α (f x))
    (hp : ∀ p, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x p) :
    ∃ L : X →L[ℝ] (space M α), ∀ x p, ev M α (L x) p = f x p :=
  bounded_lift f hc hh hp

end MAKH.CTW.HSpace
