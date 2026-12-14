module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module Metric
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Abp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

example (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Set (Icc (0:ℝ) 1) :=
  Parameters n hw F

example (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  PathBounds n hw F

variable {n : ℕ} {F : M → ℝ}

example [Nonempty M] [IsManifold 𝓘(ℝ,E) ∞ M] (hw : IsPositiveForm J ωg) (F : M → ℝ) :
    (⟨0,by simp⟩ : Icc (0:ℝ) 1) ∈ Parameters n hw F :=
  path_zero hw F

variable [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathBounds n hw F) :
    IsClosed (Parameters n hw F) :=
  path_closed hd hJ hw hf hD

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hf : Continuous F) (hD : PathBounds n hw F)
    (ho : IsOpen (Parameters n hw F)) :
    ∃ (φ : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ ∧ solution n hw hw φ F b :=
  endpoint_of_open hd hJ hw hf hD ho

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F)
    (h : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
      ∃ (u : M → ℝ) (b : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ solution n hw hw u f b) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 :=
  two_background hd hJ hw hχ hF h
