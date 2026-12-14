module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module ContinuousLinearMap
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

example (A : M → Tensor E) : TwoField E M :=
  liftForms A

variable [IsManifold 𝓘(ℝ,E) ∞ M]

example (A : M → Tensor E) (p : M) :
    atCenter (liftForms A) p = A p :=
  liftForms_center A p

variable {J : EndField E M} {ωg χ : TwoField E M} {φ F : M → ℝ} {b : ℝ}

example (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ) (ωg : TwoField E M)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    inFrameForm (liftForms (potentialForm φ (inFrame J) (atCenter ωg))) p z =
      localForm (inFrame J p) (inFrameForm ωg p) (localPotential E φ p) z :=
  liftForms_chart hJ hu ωg p hz

variable [FiniteDimensional ℝ E] {n : ℕ}

example (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (hs : solution n hw hχ φ F b) :
    IsPositiveForm J (liftForms (potentialForm φ (inFrame J) (atCenter ωg))) :=
  solution_background hJ hw hχ hu hs
