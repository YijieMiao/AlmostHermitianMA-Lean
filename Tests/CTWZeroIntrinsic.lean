module

import MAKH

open MAKH MAKH.AH MAKH.Intrinsic Bundle Module
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ x, -C ≤ φ x ∧ φ x ≤ 0 :=
  potential_bounds hd hJ hw hχ K

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ), solution n hw hw φ F 0 →
      (∀ x, |F x| ≤ K) → ∀ x, |φ x| ≤ C :=
  ctw_zero_order hd hJ hw K

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ p, |F p| ≤ K) → |b| ≤ C ∧ ∀ p, (-C ≤ φ p ∧ φ p ≤ 0) ∧
        ∃ f : ℝ, Real.exp (-C) ≤ f ∧ f ≤ Real.exp C ∧
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
         f • realWedge (atCenter ωg p) (center_skew hw p) ^ n :=
  uniform_zero_order hd hJ hw hχ K
