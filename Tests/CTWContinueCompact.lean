module
import MAKH
open Bundle Set Filter Metric Topology
open scoped Manifold ContDiff

namespace MAKH.CTW

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [CompactSpace M]

example [ChartedSpace E M] (T : X →L[ℝ] C(M, ℝ))
    (hu : ∀ x, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 1 (T x)) :
    Equicontinuous (fun x : closedBall (0 : X) 1 ↦ ⇑(T x)) :=
  unit_equicontinuous T hu

end MAKH.CTW
