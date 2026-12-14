module
import MAKH
open Set Metric Filter Topology
open scoped ContDiff

namespace MAKH.CTW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

example (f : E → F) (x y : E) :
    dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) y) =
    dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) :=
  hessian_dist f x y

end MAKH.CTW
