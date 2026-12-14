module
import MAKH
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) {u : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (c : ℝ)
    (he : ∀ p, realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + c) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    ContMDiff I₀ 𝓘(ℝ) ∞ F :=
  log_residual_smooth hd hJ hw hu c he

end MAKH.CTW
