module

import MAKH

open MAKH Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

example (x y : Fin n → Module.Dual ℝ E) (i : Fin n) (u : E) :
    complexFrame x y i u = (x i u : ℂ) + (y i u : ℂ) * Complex.I :=
  complexFrame_apply x y i u

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) (u v : E) :
    wedgeEval ![u, v] (hermitianForm A z) =
      2 * (star (fun i ↦ z i u) ⬝ᵥ A *ᵥ (fun i ↦ z i v)).im :=
  hermitianForm_eval hA z u v

example (x y : Fin n → Module.Dual ℝ E) :
    hermitianForm 1 (complexFrame x y) = frameForm x y (fun _ ↦ 1) :=
  hermitianForm_unit x y

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) :
    (hermitianForm A z) ^ n = A.det.re • (hermitianForm 1 z) ^ n :=
  hermitianForm_top hA z

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (x y : Fin n → Module.Dual ℝ E) :
    (hermitianForm A (complexFrame x y)) ^ n =
      A.det.re • (frameForm x y (fun _ ↦ 1)) ^ n :=
  hermitianForm_pow hA x y

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (hermitianForm A (complexFrame torusDx torusDy)) ^ n =
      c • (torusForm (fun _ : Fin n ↦ 1)) ^ n ↔ A.det.re = c :=
  hermitianForm_torus_iff hA c

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ) {J : E → E} (hJ : ∀ i u, z i (J u) = Complex.I * z i u)
    (u v : E) :
    wedgeEval ![J u, J v] (hermitianForm A z) = wedgeEval ![u, v] (hermitianForm A z) :=
  hermitianForm_invariant hA z hJ u v

example {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef)
    (z : Fin n → E →ₗ[ℝ] ℂ) {J : E → E} (hJ : ∀ i u, z i (J u) = Complex.I * z i u)
    {u : E} (hu : (fun i ↦ z i u) ≠ 0) :
    0 < wedgeEval ![u, J u] (hermitianForm A z) :=
  hermitianForm_pos hA z hJ hu

example {x y : Fin n → Module.Dual ℝ E}
    (hs : Function.Surjective (fun u ↦ fun i ↦ (x i u, y i u))) :
    (frameForm x y (fun _ ↦ 1)) ^ n ≠ 0 :=
  frameForm_unit_pow_ne_zero hs

-- Two distinct positive Hermitian tensors in the same coframe.
example {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {x y : Fin n → Module.Dual ℝ E}
    (hs : Function.Surjective (fun u ↦ fun i ↦ (x i u, y i u))) (c : ℝ) :
    (hermitianForm A (complexFrame x y)) ^ n =
      c • (hermitianForm B (complexFrame x y)) ^ n ↔ A.det = (c : ℂ) * B.det :=
  hermitianForm_equation hA hB hs c
