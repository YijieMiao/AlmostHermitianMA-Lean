module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Real exterior forms in a complex frame

We use the convention `i dzᵢ ∧ d z̄ᵢ = 2 dxᵢ ∧ dyᵢ`. Coordinates in the
standard frame are explicit real pairs. Wedge multiplication is the ordinary
product of the exterior algebra of the real dual.
-/

namespace MAKH

open ExteriorAlgebra

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Form of a diagonal Hermitian matrix in a prescribed coframe. -/
noncomputable def frameForm (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  ∑ i, (2 * a i) • (ι ℝ (x i) * ι ℝ (y i))

/-- Real-coordinate differential on the standard torus chart. -/
noncomputable def torusDx (i : Fin n) : Module.Dual ℝ (Fin n → ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj i)

/-- Imaginary-coordinate differential on the standard torus chart. -/
noncomputable def torusDy (i : Fin n) : Module.Dual ℝ (Fin n → ℝ × ℝ) :=
  (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.proj i)

/-- Real exterior form of the diagonal Hermitian matrix with entries a. -/
noncomputable def torusForm (a : Fin n → ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (Fin n → ℝ × ℝ)) :=
  frameForm torusDx torusDy a

/-- The real alternating pairing corresponding to the diagonal form. -/
noncomputable def torusPair (a : Fin n → ℝ) (X Y : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, (2 * a i) * ((X i).1 * (Y i).2 - (X i).2 * (Y i).1)

/-- Diagonal rank-one perturbation in the i-th complex coordinate. -/
noncomputable def torusRankOne (i : Fin n) (B : ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (Fin n → ℝ × ℝ)) :=
  torusForm (fun j ↦ if j = i then 1 + B else 1)

end MAKH
