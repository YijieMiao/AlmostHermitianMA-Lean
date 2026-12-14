module

import MAKH

open MAKH MAKH.AH MAKH.Intrinsic Bundle Set
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {n : ℕ} (hDim : Module.finrank ℝ E = 2*n)
  {J : EndField E M} {ωg χ : TwoField E M}
  (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)

example (g : ∀ p v w, ωg p v (J p w) = inner ℝ v w) (p : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (v w : E) :
    inFrameForm ωg p z v (inFrame J p z w) = Riemannian.chartMetric p z v w :=
  background_metric g p hz v w

include hDim hJ hw hχ

example :
    ∃ (G : M → ℝ) (V : M → (Fin n → ℂ) → E),
      (∀ x, realWedge (atCenter ωg x) (center_skew hw x) ^ n =
        Real.exp (G x) • realWedge (atCenter χ x) (center_skew hχ x) ^ n) ∧
      (∀ x, Function.Bijective (V x)) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        ∃ A, InUnitaryCoordinates (inFrame J) V G F u b A :=
  common_frames hDim hJ hw hχ

variable [CompactSpace M] [Nonempty M]

example :
    ∃ G : M → ℝ, (∀ x, realWedge (atCenter ωg x) (center_skew hw x) ^ n =
        Real.exp (G x) • realWedge (atCenter χ x) (center_skew hχ x) ^ n) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      ∃ x y, (∀ z, u x ≤ u z) ∧ (∀ z, u z ≤ u y) ∧ G x - F x ≤ b ∧ b ≤ G y - F y :=
  MAKH.AH.normalization hDim hJ hw hχ

example {u v F : M → ℝ} {b c : ℝ}
    (hu : solution n hw hχ u F b) (hv : solution n hw hχ v F c) : b = c :=
  constant_unique hDim hJ hw hχ hu hv
