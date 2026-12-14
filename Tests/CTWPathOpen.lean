module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

example (n : ℕ) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y) : Prop :=
  ShiftRange n hw ev ι

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (ev (ι z)))
    (hW : MixedVolume n hw ev ι) (hr : ShiftRange n hw ev ι) :
    ∀ᶠ g in 𝓝 (0:Y), ∃ (z : X) (c : ℝ), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev g p + c) • realWedge (atCenter ωg p) (center_skew hw p) ^ n :=
  relative_open hd hJ hw ev ι hev he hmul hi hk hu hW hr

example (n : ℕ) (hw : IsPositiveForm J ωg) (F : M → ℝ) : Prop :=
  PathRegularity n hw F

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (ev (ι z)))
    (hf : ∃ y, ∀ p, ev y p = F p)
    (hr : ∀ (t : Icc (0:ℝ) 1) (φ : M → ℝ) (b : ℝ)
      (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
      (hs : solution n hw hw φ (fun p ↦ (t:ℝ)*F p) b),
      let hΩ := solution_background hJ hw hw hφ hs
      MixedVolume n hΩ ev ι ∧ ShiftRange n hΩ ev ι)
    (hboot : PathRegularity n hw F) :
    IsOpen (Parameters n hw F) :=
  path_open hd hJ hw ev ι hev he hmul hi hk hu hf hr hboot

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hi : Function.Injective ι) (hk : IsCompactOperator ι)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (ev (ι z)))
    (hr : ∀ (Ω : TwoField E M) (hΩ : IsPositiveForm J Ω),
      MixedVolume n hΩ ev ι ∧ ShiftRange n hΩ ev ι)
    (ha : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
      (∃ y, ∀ p, ev y p = f p) ∧ PathRegularity n hw f ∧ PathBounds n hw f)
    (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F) :
    ∃! w : (M → ℝ) × ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w.1 ∧ solution n hw hχ w.1 F w.2 :=
  existence_of_estimates hd hJ hw hχ ev ι hev he hmul hi hk hu hr ha hF
