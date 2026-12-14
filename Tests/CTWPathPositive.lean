module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Matrix Module
open scoped Manifold ContDiff ComplexOrder MatrixOrder
open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

example {A : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hd : finrank ℝ E = 2*n) (j : E →L[ℝ] E) (hjj : ∀ X, j (j X) = -X)
    (ha : ∀ i X Y, A i X Y = -A i Y X) (ht : ∀ i X Y, A i (j X) (j Y) = A i X Y)
    (hb : ∀ X Y, B X Y = -B Y X) (hB : ∀ X Y, B (j X) (j Y) = B X Y)
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (j X) (j Y) = χ X Y) (hpχ : ∀ X, X ≠ 0 → 0 < χ X (j X))
    (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (hp : ∀ i X, X ≠ 0 → 0 < A i X (j X))
    {f : ℕ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c)) (hpos : 0 < c)
    (he : ∀ i, realWedge (A i) (ha i) ^ n = f i • realWedge χ hs ^ n) :
    (∀ X, X ≠ 0 → 0 < B X (j X)) ∧ realWedge B hb ^ n = c • realWedge χ hs ^ n :=
  positive_limit hd j hjj ha ht hb hB χ hs htχ hpχ h hp hc hpos he

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}
  {J : EndField E M} {ωg χ : TwoField E M}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {b : ℝ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hb : Tendsto β atTop (𝓝 b)) (hK : CoordinateCover p K)
    (hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ) (hconv : ChartConvergence p K φ ψ) :
    solution n hw hχ ψ f b :=
  limit_solution hd hJ hw hχ hs hF hb hK hv hconv
