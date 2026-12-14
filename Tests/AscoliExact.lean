module

import MAKH

open Bundle Filter Topology Set
open scoped Manifold ContDiff
open MAKH MAKH.AH MAKH.Chart

variable {ι τ : Type*} [Fintype ι] [Fintype τ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (D : ℝ)
    (e : OrthonormalBasis τ ℝ E) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (φ F : ℕ → M → ℝ) (β : ℕ → ℝ) (f : M → ℝ)
      (p : ι → M) (K : ι → Set E) (κ C α : ℝ) (H : ι → τ → τ → ℝ),
    (∀ i, solution n hw hχ (φ i) (F i) (β i)) →
    (∀ i x, |F i x| ≤ D) → (∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x))) →
    CoordinateCover p K → 0 < κ → (∀ i, EllipticWindow J ωg κ (φ i)) →
    0 ≤ C → (∀ i a, ∀ x ∈ interior (K a), JetBound C (localPotential E (φ i) (p a)) x) →
    0 < α → (∀ a j k, 0 ≤ H a j k) →
    (∀ i a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
      partialHolderQuotient α (localPotential E (φ i) (p a)) (e j) (e k) x y ≤ H a j k) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ L ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ (∀ u c, solution n hw hχ u f c → ψ = u ∧ b = c) ∧
      EllipticWindow J ωg κ ψ ∧
      (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x) ∧
      (∀ a j k, partialHolderSeminorm α (localPotential E ψ (p a)) (e j) (e k)
        (interior (K a)) ≤ H a j k) ∧
      ((∑ a, ∑ j, ∑ k, partialHolderSeminorm α (localPotential E ψ (p a)) (e j) (e k)
        (interior (K a))) ≤ ∑ a, ∑ j, ∑ k, H a j k) ∧
      ∀ γ : ℝ, 0 < γ → γ < α → ∀ a j k,
        Tendsto (fun i ↦ partialHolderSeminorm γ
          (localPotential E (φ (σ i)) (p a) - localPotential E ψ (p a))
          (e j) (e k) (interior (K a))) atTop (𝓝 0) :=
  solution_ascoli_holder (ι := ι) hd hJ hw hχ D e
