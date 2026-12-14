module

import MAKH

open MAKH MAKH.AH MAKH.Abp MAKH.Intrinsic Set Metric MeasureTheory Module Bundle
open scoped Manifold ContDiff

example (m : ℕ) (a D ρ V d I : ℝ)
    (ha : 0 < a) (hρ : 0 < ρ) (hV : 0 < V) (hd : a+1 ≤ d)
    (h : ρ ^ m * ((a / (4*(d+a+1))) ^ m * V) * d ^ (m+1) ≤ 2 * D * I) :
    d ≤ 2*D / (ρ ^ m * ((a/8) ^ m * V)) * I :=
  depth_cancel m ha hρ hV hd h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [Nonempty M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (j : M → E → E →L[ℝ] E) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) :
    potentialForm 0 j Ω x = Ω x := zero_potentialForm j Ω x

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ G : M → ℝ, solution n hw hχ (0 : C(M,ℝ)) G 0 :=
  zero_solution hd hJ hw hχ

variable [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [MeasurableSpace M] [BorelSpace M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K : ℝ) :
    ∃ (W : List (M × ℝ)) (A C : ℝ), 0 < A ∧ 0 < C ∧
      (∀ P ∈ W, validPatch E P) ∧
      (∀ q, ∃ P ∈ W, q ∈ (chartAt E P.1).source ∧
        chartAt E P.1 q ∈ closedBall (chartAt E P.1 P.1) P.2) ∧
      ∀ (u : C(M,ℝ)) (F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ K) → A ≤ ‖u‖ →
        ‖u‖ ≤ C * ∫ x, |u x| ∂atlasMeasure μ W :=
  depth_to_integral μ hd hJ hw hχ K

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (K : ℝ)
    (hI : ∀ W : List (M × ℝ), (∀ P ∈ W, validPatch E P) →
      ∃ L : ℝ, ∀ (φ : C(M,ℝ)) (F : M → ℝ) (b : ℝ),
        solution n hw hχ φ F b → (∀ x, |F x| ≤ K) → (∫ x, |φ x| ∂atlasMeasure μ W) ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) → ∀ y, -C ≤ φ y ∧ φ y ≤ 0 :=
  c0_of_atlas_integral μ hd hJ hw hχ K hI
