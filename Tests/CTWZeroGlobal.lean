module

import MAKH

open MAKH MAKH.Abp MAKH.AH Bundle Set MeasureTheory Module
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]

example (R : M × ℝ → Prop) (h₀ : ∃ P, validPatch E P ∧ R P)
    (hstep : ∀ P Q, validPatch E P → validPatch E Q → R P →
      ∀ x ∈ patchOpen E P, x ∈ patchOpen E Q → R Q) :
    ∀ Q, validPatch E Q → R Q :=
  patch_propagation R h₀ hstep

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (n : ℕ) :
    ∃ c : (M → ℝ) → ℝ, ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∫ x, |Real.log (1-u x)-c u| ∂atlasMeasure μ W) ≤ C :=
  log_atlas_center μ hJ hw hχ n

include μ in
example {n : ℕ} (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 :=
  c0_uniform μ hd hJ hw hχ K
