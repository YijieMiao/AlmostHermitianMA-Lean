module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    NormedRing (space M α) :=
  ring M α

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    NormedAlgebra ℝ (space M α) :=
  algebra M α

example {x y w B C : ℝ} (h₁ : ‖x‖ ≤ B) (h₂ : ‖y‖ ≤ B)
    (hd : ‖w * (x-y)‖ ≤ C) : ‖mat w x y‖ ≤ B+C :=
  mat_bound h₁ h₂ hd

example {C : ℝ≥0} (f : C(M,ℝ)) (hf : HolderWith C α f) :
    ∃ x : space M α, ev M α x = f ∧ ‖x‖ ≤ ‖f‖ + (C:ℝ) :=
  lift_holder f hf

example (x : space M α) : HolderWith ‖x‖₊ α (ev M α x) :=
  holder x

example (f : C(M,ℝ)) :
    f ∈ Set.range (ev M α) ↔ MemHolder α f :=
  range_iff f

end MAKH.CTW.HSpace
