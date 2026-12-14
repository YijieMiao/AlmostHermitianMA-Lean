module

public import MAKH.Projection
public import MAKH.FrameChange

@[expose] public section
noncomputable section
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Complex Hessian in a fixed complex frame with the convention
ddᶜ = 2i∂∂̄. The ambient coordinates need not be orthonormal. -/
def matrix (J : E →L[ℝ] E) (v : Fin n → E) (f : E → ℝ) (x : E) :
    Matrix (Fin n) (Fin n) ℂ :=
  let B := Chart.complexHessian (fun _ => J) f x
  Matrix.of fun i k => (⟨B (v i) (J (v k)), B (v i) (v k)⟩ : ℂ)

/-- Density in the chosen frame, relative to the volume form in which
the identity Hermitian matrix has density one. -/
def density (J : E →L[ℝ] E) (v : Fin n → E) (f : E → ℝ) (x : E) : ℝ :=
  (matrix J v f x).det.re

end MAKH.BT
