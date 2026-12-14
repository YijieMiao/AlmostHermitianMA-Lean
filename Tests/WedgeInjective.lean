module

import MAKH

open MAKH ExteriorAlgebra Matrix
open scoped ComplexOrder MatrixOrder

variable {n k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

example (v : Fin k → E) (u : ⋀[ℝ]^k (Module.Dual ℝ E)) :
    wedgeEval v u = exteriorPower.pairingDual ℝ E k u (exteriorPower.ιMulti ℝ k v) :=
  wedgeEval_pairing v u

example [FiniteDimensional ℝ E] (u : ⋀[ℝ]^k (Module.Dual ℝ E)) (v : Fin k → E) :
    wedgeEquiv E k u v = wedgeEval v u :=
  wedgeEquiv_apply u v

example [FiniteDimensional ℝ E] {u v : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hu : u ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (hv : v ∈ ⋀[ℝ]^k (Module.Dual ℝ E))
    (he : ∀ f : Fin k → E, wedgeEval f u = wedgeEval f v) : u = v :=
  wedgeEval_ext hu hv he

example [FiniteDimensional ℝ E] {u v : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hu : u ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) (hv : v ∈ ⋀[ℝ]^2 (Module.Dual ℝ E))
    (he : ∀ a b, wedgeEval ![a, b] u = wedgeEval ![a, b] v) : u = v :=
  wedgeEval_two_ext hu hv he

example (x y : Module.Dual ℝ E) : ι ℝ x * ι ℝ y ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) :=
  wedgePair_mem x y

example (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    frameForm x y a ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) :=
  frameForm_mem x y a

example (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm A z ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) :=
  hermitianForm_mem A z

example [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hω : ∀ u v, ω u v = -ω v u) :
    asRealWedge ω hω ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) :=
  asRealWedge_mem ω hω

example [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) (u v : E) :
    wedgeEval ![u, v] (asRealWedge ω hω) = ω u v :=
  asRealWedge_eval ω hω u v

example [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) {w : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hw : w ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) :
    asRealWedge ω hω = w ↔ ∀ u v, wedgeEval ![u, v] w = ω u v :=
  asRealWedge_eq_iff ω hω hw

example {w : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hw : w ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) (n : ℕ) :
    w ^ n ∈ ⋀[ℝ]^(2 * n) (Module.Dual ℝ E) :=
  wedge_two_pow_mem hw n

example [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ)
    (hf : ∀ u v, ω u v = (star (fun i ↦ z i u) ⬝ᵥ A *ᵥ (fun i ↦ z i v)).im) :
    asRealWedge ω hω = (1 / 2 : ℝ) • hermitianForm A z :=
  asRealWedge_hermitian ω hω hA z hf
