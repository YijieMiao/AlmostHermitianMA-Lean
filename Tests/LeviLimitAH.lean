module

import MAKH

noncomputable section
open Bundle MAKH MAKH.AH MAKH.Intrinsic MAKH.Chart Filter Topology
open scoped Manifold ContDiff

section Equation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [CompactSpace M] [Nonempty M]

example {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (J : EndField E M) (ωg χ : TwoField E M)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (φs Fs : ℕ → M → ℝ) (bs : ℕ → ℝ) (φ F : M → ℝ) (b : ℝ)
    (hs : ∀ m, solution n hw hχ (φs m) (Fs m) (bs m))
    (hF : ∀ x, Tendsto (fun m ↦ Fs m x) atTop (𝓝 (F x))) (hb : Tendsto bs atTop (𝓝 b))
    (U : M → Set E) (ho : ∀ x, IsOpen (U x)) (hx : ∀ x, chartAt E x x ∈ U x)
    (hU : ∀ x, U x ⊆ (chartAt E x).target)
    (p : M → E → E →L[ℝ] ℝ) (q : M → E → E →L[ℝ] E →L[ℝ] ℝ)
    (h₀ : TendstoUniformly φs φ atTop)
    (h₁ : ∀ x, TendstoLocallyUniformlyOn
      (fun m ↦ fderiv ℝ (φs m ∘ (chartAt E x).symm)) (p x) atTop (U x))
    (h₂ : ∀ x, TendstoLocallyUniformlyOn
      (fun m ↦ fderiv ℝ (fderiv ℝ (φs m ∘ (chartAt E x).symm))) (q x) atTop (U x))
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ m x X, let Y := inFrame J x (chartAt E x x) X
      κ * atCenter ωg x X Y ≤ potentialForm (φs m) (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm (φs m) (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y) :
    solution n hw hχ φ F b ∧
    ∀ x X, let Y := inFrame J x (chartAt E x x) X
      κ * atCenter ωg x X Y ≤ potentialForm φ (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm φ (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y :=
  solution_limit hd hJ hw hχ hs ho hx hU h₀ h₁ h₂ hκ hell hF hb

end Equation

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M ι κ : Type*} [Fintype ι] [Fintype κ] {φ : ℕ → M → ℝ} {ψ : M → ℝ}
    (σ : ι → E → M) (V : ι → Set E) (e : κ → E)
    (α : ℝ) (C : ι → κ → κ → ℝ) (hC : ∀ a j k, 0 ≤ C a j k)
    (h₂ : ∀ a, ∀ z ∈ V a, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (φ i ∘ σ a)) z)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (ψ ∘ σ a)) z)))
    (hα : ∀ i a j k, ∀ x ∈ V a, ∀ y ∈ V a, x ≠ y →
      partialHolderQuotient α (φ i ∘ σ a) (e j) (e k) x y ≤ C a j k) :
    (∀ a j k, partialHolderSeminorm α (ψ ∘ σ a) (e j) (e k) (V a) ≤ C a j k) ∧
    (∑ a, ∑ j, ∑ k, partialHolderSeminorm α (ψ ∘ σ a) (e j) (e k) (V a)) ≤
      ∑ a, ∑ j, ∑ k, C a j k :=
  finite_partial_limit σ V e α C hC h₂ hα
