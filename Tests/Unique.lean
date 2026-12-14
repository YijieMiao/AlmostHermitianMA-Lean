module

import MAKH

open MAKH MAKH.AH MAKH.Intrinsic Bundle
open scoped Manifold ContDiff

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M}

-- Original classical uniqueness, including b. No solution-independent
-- ellipticity constant, differentiability of F, or fixed frame is supplied.
example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ ψ F : M → ℝ} {b c : ℝ} (hu : solution n hw hχ φ F b)
    (hv : solution n hw hχ ψ F c) : φ = ψ ∧ b = c :=
  MAKH.AH.solution_unique hd hJ hw hχ hu hv

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ K) → |b| ≤ C ∧ ∀ x, ∃ f : ℝ, Real.exp (-C) ≤ f ∧ f ≤ Real.exp C ∧
        realWedge (potentialForm u (inFrame J) (atCenter ωg) x)
          (potentialForm_skew u _ _ x (center_skew hw x)) ^ n =
            f • realWedge (atCenter ωg x) (center_skew hw x) ^ n :=
  density_bounds hd hJ hw hχ K
