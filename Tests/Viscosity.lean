module

import MAKH

open MAKH MAKH.AH MAKH.Intrinsic Bundle
open scoped Manifold ContDiff

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}

-- Corollary 4.2, the comparison with any given classical pair.
-- No derivative assumptions on the viscosity solution.
example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ v F : M → ℝ} {b c : ℝ} (hu : solution n hw hχ φ F b)
    (hv : viscosity n hw hχ v F c) : v = φ ∧ c = b :=
  MAKH.AH.viscosity_unique hd hJ hu hv

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ v F : M → ℝ} {b c : ℝ} (hu : solution n hw hχ φ F b)
    (hv : viscosity n hw hχ v F c) : c = b :=
  MAKH.AH.viscosity_constant hd hJ hu hv
