module

public import MAKH.CTWRealFinite

@[expose] public section

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace MAKH.CTW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Hessian as a linear map valued in linear maps and as a
two-multilinear map have exactly the same continuity modulus. -/
theorem hessian_dist (f : E → F) (x y : E) :
    dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) y) =
    dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 f y) := by
  let L := continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin 2 ↦ E) F
  let R := continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)
  have he (z : E) : R (L (iteratedFDeriv ℝ 2 f z)) = fderiv ℝ (fderiv ℝ f) z := by
    ext v w
    change iteratedFDeriv ℝ 2 f z (Fin.snoc (fun _ ↦ v) w) = _
    rw [iteratedFDeriv_two_apply]
    simp [Fin.snoc]
  rw [← he x, ← he y]
  exact (R.isometry.dist_eq _ _).trans (L.isometry.dist_eq _ _)

end MAKH.CTW
