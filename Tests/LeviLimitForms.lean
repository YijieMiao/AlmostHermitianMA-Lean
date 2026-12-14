module

import MAKH

noncomputable section
open Filter Topology Matrix Module MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {A : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}

example (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (j : E →L[ℝ] E) (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) :
    Tendsto (fun i ↦ (frameMatrix j (A i) T e).det) atTop (𝓝 (frameMatrix j B T e).det) :=
  frameMatrix_det_limit h j T e

example [FiniteDimensional ℝ E] (hd : finrank ℝ E = 2 * n) (j : E →L[ℝ] E)
    (hjj : ∀ X, j (j X) = -X)
    (ha : ∀ i X Y, A i X Y = -A i Y X) (ht : ∀ i X Y, A i (j X) (j Y) = A i X Y)
    (hb : ∀ X Y, B X Y = -B Y X) (hB : ∀ X Y, B (j X) (j Y) = B X Y)
    (χ : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ X Y, χ X Y = -χ Y X)
    (htχ : ∀ X Y, χ (j X) (j Y) = χ X Y) (hpχ : ∀ X, X ≠ 0 → 0 < χ X (j X))
    (h : ∀ X Y, Tendsto (fun i ↦ A i X Y) atTop (𝓝 (B X Y)))
    (hp : ∀ i X, X ≠ 0 → 0 < A i X (j X)) (hpB : ∀ X, X ≠ 0 → 0 < B X (j X))
    {f : ℕ → ℝ} {c : ℝ} (hc : Tendsto f atTop (𝓝 c))
    (he : ∀ i, realWedge (A i) (ha i) ^ n = f i • realWedge χ hs ^ n) :
    realWedge B hb ^ n = c • realWedge χ hs ^ n :=
  realWedge_limit hd j hjj ha ht hb hB χ hs htχ hpχ h hp hpB hc he
