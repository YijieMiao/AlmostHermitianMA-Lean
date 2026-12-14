module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong MAKH.Abp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y] [CompleteSpace Y]
  {M : Type*} [TopologicalSpace M]

example (ev : Y →L[ℝ] C(M,ℝ))
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    {V : X → Y} {L : X →L[ℝ] Y} (hV : HasStrictFDerivAt V L 0) (h0 : V 0 = 1) :
    ∃ A : X → Y, A 0 = 0 ∧ HasStrictFDerivAt A L 0 ∧
      ∀ᶠ z in 𝓝 (0:X), ∀ p, ev (V z) p = Real.exp (ev (A z) p) :=
  local_log_volume ev he hmul hV h0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

example (n : ℕ) (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y) : Prop :=
  MixedVolume n hw ev ι

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hev : Function.Injective ev) (he : ∀ p, ev 1 p = 1)
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hW : MixedVolume n hw ev ι) (m : X →L[ℝ] ℝ) :
    ∃ (A : X → Y) (L : X →L[ℝ] Y), A 0 = 0 ∧
      HasStrictFDerivAt A (L - m.smulRight 1) 0 ∧
      (∀ z, Canonical n hw (ev (ι z)) (ev (L z))) ∧
      ∀ᶠ z in 𝓝 (0:X), ∀ p,
        realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
          (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
        Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n :=
  residual_of_mixed hd hJ hw ev ι hev he hmul hW m
