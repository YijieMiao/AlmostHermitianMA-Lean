module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

example (M : Type*) [MetricSpace M] : Type _ :=
  Carrier M

example (w x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  mat w x y

example (w x y : ℝ) (v : ℝ × ℝ) :
    mat w x y v = (x*v.1 + w*(x-y)*v.2,y*v.2) :=
  mat_apply w x y v

example (w x y a b : ℝ) : mat w x y * mat w a b = mat w (x*a) (y*b) :=
  mat_mul w x y a b

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    Subalgebra ℝ (Carrier M) :=
  space M α

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    IsClosed (space M α : Set (Carrier M)) :=
  closed M α

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    CompleteSpace (space M α) :=
  complete M α

example (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    (space M α) →L[ℝ] C(M,ℝ) :=
  ev M α

example : Function.Injective (ev M α) :=
  injective

example (p : M) : ev M α 1 p = 1 :=
  one p

example (x y : space M α) (p : M) :
    ev M α (x*y) p = ev M α x p * ev M α y p :=
  mul x y p

end MAKH.CTW.HSpace
