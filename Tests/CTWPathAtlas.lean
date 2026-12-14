module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M]

example (ev : Y →L[ℝ] C(M,ℝ))
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (U : Set M) (A : X → M → Tensor E)
    (ha : ∀ z p u v, A z p u v = -A z p v u)
    (hb : ∀ u v, ∃ B : ℝ × X →L[ℝ] Y,
      ∀ z : X, ∀ p ∈ U, ev (B (1,z)) p = A z p u v)
    (k : ℕ) (L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ) :
    ∃ W : (ℝ × X) [×k]→L[ℝ] Y, ∀ z : X, ∀ p ∈ U,
      ev (W (fun _ ↦ (1,z))) p = L (realWedge (A z p) (ha z p) ^ k) :=
  local_mixed_power ev he hmul U A ha hb k L

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (he : ∀ p, ev 1 p = 1) (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (hu : ∀ z, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (ev (ι z)))
    {I : Type*} [Fintype I] (p : I → M) (c : I → Y)
    (L : I → ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ)
    (hs : ∀ i q, ev (c i) q ≠ 0 → q ∈ (chartAt E (p i)).source)
    (hc : ∀ q, ∑ i, ev (c i) q * L i
        (realWedge (inFrameForm ωg (p i) (chartAt E (p i) q)) (form_skew hw _ _) ^ n) = 1)
    (hb : ∀ i u v, ∃ B : ℝ × X →L[ℝ] Y, ∀ z : X, ∀ q, ev (c i) q ≠ 0 →
      ev (B (1,z)) q = localForm (inFrame J (p i)) (inFrameForm ωg (p i))
        (localPotential E (ev (ι z)) (p i)) (chartAt E (p i) q) u v) :
    MixedVolume n hw ev ι :=
  mixed_of_atlas hd hJ hw ev ι he hmul hu p c L hs hc hb
