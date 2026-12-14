module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {φ ψ F : M → ℝ} {b : ℝ}

example (φ : M → ℝ) (J : EndField E M) (ωg : TwoField E M) (c : ℝ) (p : M) :
    potentialForm (fun x ↦ φ x - c) (inFrame J) (atCenter ωg) p =
    potentialForm φ (inFrame J) (atCenter ωg) p :=
  translate_form φ J ωg c p

variable [IsManifold 𝓘(ℝ,E) ∞ M]

example (hJ : IsComplexField J) (ωg : TwoField E M)
    (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 φ) (hψ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) (p : M) :
    potentialForm ψ (inFrame J)
      (atCenter (liftForms (potentialForm φ (inFrame J) (atCenter ωg)))) p =
    potentialForm (φ + ψ) (inFrame J) (atCenter ωg) p :=
  combined_form hJ ωg hφ hψ p

variable [FiniteDimensional ℝ E] [CompactSpace M] [ConnectedSpace M] {n : ℕ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 φ)
    (he : ∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
      (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    ∃ c : ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 (fun p ↦ φ p - c) ∧
      solution n hw hχ (fun p ↦ φ p - c) F b :=
  normalize_equation hd hJ hw hχ hu he

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (t r : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (hs : solution n hw hw φ (fun p ↦ t * F p) b)
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 ψ) {c : ℝ}
    (he : let Ω := liftForms (potentialForm φ (inFrame J) (atCenter ωg))
          let hΩ := solution_background hJ hw hw hu hs
          ∀ p, realWedge (potentialForm ψ (inFrame J) (atCenter Ω) p)
            (potentialForm_skew ψ _ _ p (center_skew hΩ p)) ^ n =
          Real.exp ((r-t) * F p + c) • realWedge (atCenter Ω p) (center_skew hΩ p) ^ n) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 u ∧
      solution n hw hw u (fun p ↦ r * F p) (b+c) :=
  relative_step hd hJ hw t r hu hs hv he
