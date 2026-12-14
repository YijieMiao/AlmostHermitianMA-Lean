module
import MAKH
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open Matrix
variable {I : E →L[ℝ] E} {b : Fin n → E}

example (J : E →L[ℝ] E) (v : Fin n → E) : (Fin n → ℂ) →ₗ[ℝ] E :=
  frameLinear J v

example (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (J : E →L[ℝ] E) (v : Fin n → E) : ℝ :=
  frameVolume B J v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example (hv : SpansComplex J v) (B : E ≃ₗ[ℝ] (Fin n → ℂ)) :
    0 < frameVolume B J v :=
  SpansComplex.volume_pos hv B

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (a : ℂ) (w : Fin n → ℂ) :
    frameLinear J v (a • w) = a.re • frameLinear J v w + a.im • J (frameLinear J v w) :=
  realize_smul hJ v a w

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (P : Matrix (Fin n) (Fin n) ℂ) :
    frameLinear J v ∘ₗ P.toLin'.restrictScalars ℝ =
      frameLinear J (fun i => realize J v (fun k => P k i)) :=
  realize_matrix hJ v P

end MAKH.BT
