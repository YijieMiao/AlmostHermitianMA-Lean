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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (hJ : ∀ X, J (J X) = -X)
    (v : Fin n → E) (P : Matrix (Fin n) (Fin n) ℂ) :
    frameVolume B J (fun i => realize J v (fun k => P k i)) =
      frameVolume B J v * Complex.normSq P.det :=
  frameVolume_matrix B hJ v P

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
example (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (L : E →L[ℝ] E)
    (hL : ∀ X, L (I X) = J (L X)) (b : Fin n → E) :
    frameVolume B J (fun i => L (b i)) = |L.det| * frameVolume B I b :=
  frameVolume_pull B L hL b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

example (hv : SpansComplex J v)
    (B : E ≃ₗ[ℝ] (Fin n → ℂ)) (hJ : ∀ X, J (J X) = -X)
    (L : E →L[ℝ] E) (hL : ∀ X, L (I X) = J (L X)) (b : Fin n → E)
    (φ : E → ℝ) (y : E) :
    density J (fun i => L (b i)) φ y =
      (|L.det| * (frameVolume B I b / frameVolume B J v)) * density J v φ y :=
  SpansComplex.density_jacobian hv B hJ L hL b φ y

end MAKH.BT
