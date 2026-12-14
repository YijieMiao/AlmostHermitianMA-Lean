module

import MAKH

open Bundle MAKH.AH MAKH.CTW
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example (hd : Module.finrank ℝ E = 2 * n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (v : C^∞⟮I₀,M; ℝ⟯) :
    ∃ g : C(M,ℝ), Canonical n hw v g ∧ ContMDiff I₀ 𝓘(ℝ) ∞ g :=
  smooth_canonical hd hj hw v

example (hd : Module.finrank ℝ E = 2 * n) (hj : IsComplexField J)
    {hw : IsPositiveForm J ωg} {u f : M → ℝ}
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hc : Canonical n hw u f) :
    ContMDiff I₀ 𝓘(ℝ) ∞ f :=
  canonical_smooth hd hj hu hc
