module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module Metric Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {J₀ : E → E →L[ℝ] E} {Ω : E → Tensor E} {u : E → ℝ}

variable [FiniteDimensional ℝ E]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {φ F : M → ℝ} {b : ℝ}

variable [CompactSpace M] [ConnectedSpace M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ)
    (he : ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ∀ p X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X) :=
  admissible_of_equation hd hJ hw hχ hu he
