module

import MAKH

open Filter Topology Set Metric MAKH MAKH.AH MAKH.Chart
open scoped Manifold ContDiff

variable {ι : Type*} [Finite ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}

example : CoordinateCover p K ↔
    (∀ a, IsCompact (K a)) ∧ (∀ a, Convex ℝ (K a)) ∧
    (∀ a, K a ⊆ (chartAt E (p a)).target) ∧
    ∀ x, ∃ a, x ∈ (chartAt E (p a)).source ∧ chartAt E (p a) x ∈ interior (K a) := Iff.rfl

example [CompactSpace M] :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
      CoordinateCover (fun x : s ↦ x.val) (fun x ↦ closedBall (chartAt E x.val x.val) (r x.val)) :=
  exists_coordinateCover

example : ChartConvergence p K φ ψ ↔
    TendstoUniformly φ ψ atTop ∧ ∀ a,
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (localPotential E (φ i) (p a)))
      (fderiv ℝ (localPotential E ψ (p a))) atTop (interior (K a)) ∧
    TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))))
      (fderiv ℝ (fderiv ℝ (localPotential E ψ (p a)))) atTop (interior (K a)) := Iff.rfl

example (h : CoordinateCover p K)
    (hψ : ∀ a, ContDiffOn ℝ 2 (localPotential E ψ (p a)) (interior (K a))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 ψ := h.contMDiff hψ

example (β : ℕ → ℝ) (B C : ℝ)
    (h : CoordinateCover p K) (hs : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (φ i))
    (hb : ∀ i, |β i| ≤ B) (hC : 0 ≤ C)
    (hu : ∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (u : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ B ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u ∧
      ChartConvergence p K (φ ∘ σ) u ∧
      ∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x :=
  chart_ascoli h hs hb hC hu he
