module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (p : M) :
    ∃ L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ,
      let D := fun q ↦ L (realWedge (inFrameForm ωg p (chartAt E p q))
        (form_skew hw _ _) ^ n)
      D p ≠ 0 ∧ ∀ q ∈ (chartAt E p).source, ContMDiffAt I₀ 𝓘(ℝ) ∞ D q :=
  local_volume_coordinate hd hJ hw p

end MAKH.CTW
