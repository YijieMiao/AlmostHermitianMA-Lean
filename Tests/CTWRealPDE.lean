module
import MAKH
noncomputable section
open scoped Manifold
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

example (V Z : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type :=
  Data V Z

variable {V Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

example (z : V → Z) (u : V → ℝ) (x : V) : Data V Z :=
  state z u x

example {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A → ℝ) : A → A →L[ℝ] ℝ :=
  D f

example (F : Data V Z → ℝ) (q : Data V Z) : Prop :=
  Elliptic F q

example (α : ℝ≥0) (U : Set V) (f : V → Z) : Prop :=
  LocalHolder α U f

example (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (α : ℝ≥0) : Prop :=
  FirstStep V α

end MAKH.Boot
