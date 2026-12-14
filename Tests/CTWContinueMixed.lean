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
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {φ F : M → ℝ} {b : ℝ}

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 (ev (ι z)))
    (hinc : ∀ v : C^∞⟮𝓘(ℝ,E),M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hW : MixedVolume n hw ev ι) (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ F)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ) (hs : solution n hw hw φ F b) :
    MixedVolume n (solution_background hJ hw hw hφ hs) ev ι :=
  mixed_at_solution hJ hw ev ι hmul hu hinc hW hF hφ hs

end MAKH.CTW
