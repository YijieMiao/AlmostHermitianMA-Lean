module

import MAKH

noncomputable section
open MAKH MAKH.Intrinsic MAKH.Chart Filter Topology

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]

example (φs : ℕ → M → ℝ) (φ : M → ℝ)
    (hcont : ∀ m, Continuous (φs m)) (hn : ∀ m, (⨆ x, φs m x) = 0)
    (hf : TendstoUniformly φs φ atTop) :
    (⨆ x, φ x) = 0 :=
  normalized_uniform_limit hcont hn hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M]

example (n : ℕ) (hd : Module.finrank ℝ E = 2*n)
    (J : M → E → E →L[ℝ] E) (ωg χ : M → E →L[ℝ] E →L[ℝ] ℝ)
    (Ξ : M → Set E) (ho : ∀ x, IsOpen (Ξ x)) (hx : ∀ x, chartAt E x x ∈ Ξ x)
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hjj : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hs : ∀ x X Y, ωg x X Y = -ωg x Y X)
    (ht : ∀ x X Y, ωg x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ωg x X Y)
    (hp : ∀ x X, X ≠ 0 → 0 < ωg x X (J x (chartAt E x x) X))
    (hχ : ∀ x X Y, χ x X Y = -χ x Y X)
    (htχ : ∀ x X Y, χ x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = χ x X Y)
    (hpχ : ∀ x X, X ≠ 0 → 0 < χ x X (J x (chartAt E x x) X))
    (φs Fs : ℕ → M → ℝ) (bs : ℕ → ℝ) (φ F : M → ℝ) (b : ℝ)
    (hu : ∀ m x, ContDiffOn ℝ 2 (φs m ∘ (chartAt E x).symm) (Ξ x))
    (hc : ∀ m, Continuous (φs m)) (hn : ∀ m, (⨆ x, φs m x) = 0)
    (hf : TendstoUniformly φs φ atTop)
    (hF : ∀ x, Tendsto (fun m ↦ Fs m x) atTop (𝓝 (F x))) (hb : Tendsto bs atTop (𝓝 b))
    (p : M → E → E →L[ℝ] ℝ) (q : M → E → E →L[ℝ] E →L[ℝ] ℝ)
    (h₁ : ∀ x, TendstoLocallyUniformlyOn
      (fun m ↦ fderiv ℝ (φs m ∘ (chartAt E x).symm)) (p x) atTop (Ξ x))
    (h₂ : ∀ x, TendstoLocallyUniformlyOn
      (fun m ↦ fderiv ℝ (fderiv ℝ (φs m ∘ (chartAt E x).symm))) (q x) atTop (Ξ x))
    (α κ C : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hα : ∀ m x, ∀ y ∈ Ξ x, ∀ z ∈ Ξ x, y ≠ z →
      secondHolderQuotient α (φs m ∘ (chartAt E x).symm) y z ≤ C)
    (hell : ∀ m x X, κ * ωg x X (J x (chartAt E x x) X) ≤
        potentialForm (φs m) J ωg x X (J x (chartAt E x x) X) ∧
      potentialForm (φs m) J ωg x X (J x (chartAt E x x) X) ≤
        κ⁻¹ * ωg x X (J x (chartAt E x x) X))
    (he : ∀ m x, realWedge (potentialForm (φs m) J ωg x)
        (potentialForm_skew (φs m) J ωg x (hs x)) ^ n =
      Real.exp (Fs m x + bs m) • realWedge (χ x) (hχ x) ^ n) :
    (⨆ x, φ x) = 0 ∧ ∀ x,
      ContDiffOn ℝ 2 (φ ∘ (chartAt E x).symm) (Ξ x) ∧
      secondHolderSeminorm α (φ ∘ (chartAt E x).symm) (Ξ x) ≤ C ∧
      (∀ X, κ * ωg x X (J x (chartAt E x x) X) ≤
          potentialForm φ J ωg x X (J x (chartAt E x x) X) ∧
        potentialForm φ J ωg x X (J x (chartAt E x x) X) ≤
          κ⁻¹ * ωg x X (J x (chartAt E x x) X)) ∧
      (∀ X, X ≠ 0 → 0 < potentialForm φ J ωg x X (J x (chartAt E x x) X)) ∧
        realWedge (potentialForm φ J ωg x) (potentialForm_skew φ J ωg x (hs x)) ^ n =
          Real.exp (F x + b) • realWedge (χ x) (hχ x) ^ n :=
  normalized_MA_limit hd ho hx hu hc hn hf h₁ h₂ hC hα hJ hjj hs ht hp hχ htχ hpχ hκ hell hF hb he
