module

import MAKH

open Bundle Filter Topology Set MAKH MAKH.AH MAKH.Chart MAKH.Intrinsic
open scoped Manifold ContDiff

variable {ι : Type*} [Finite ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

example (φ : M → ℝ) (κ : ℝ) : EllipticWindow J ωg κ φ ↔
    ∀ x X, let Y := inFrame J x (chartAt E x x) X
      κ * atCenter ωg x X Y ≤ potentialForm φ (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm φ (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y := Iff.rfl

example [Nonempty M] {φ : ℕ → M → ℝ} {β : ℕ → ℝ} {F : ℕ → M → ℝ} {f : M → ℝ}
    {p : ι → M} {K : ι → Set E} {κ B C : ℝ}
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hK : CoordinateCover p K) (hb : ∀ i, |β i| ≤ B)
    (hκ : 0 < κ) (hell : ∀ i, EllipticWindow J ωg κ (φ i))
    (hC : 0 ≤ C) (hu : ∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ B ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ EllipticWindow J ωg κ ψ ∧
      ∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x :=
  solution_ascoli hd hJ hw hχ hs hF hK hb hκ hell hC hu he

example [ConnectedSpace M] (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (D : ℝ) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (φ F : ℕ → M → ℝ) (β : ℕ → ℝ) (f : M → ℝ)
      (p : ι → M) (K : ι → Set E) (κ C r : ℝ) (Ω : ι → ℝ → ℝ),
    (∀ i, solution n hw hχ (φ i) (F i) (β i)) →
    (∀ i x, |F i x| ≤ D) → (∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x))) →
    CoordinateCover p K → 0 < κ → (∀ i, EllipticWindow J ωg κ (φ i)) →
    0 ≤ C → (∀ i a, ∀ x ∈ K a, JetBound C (localPotential E (φ i) (p a)) x) →
    0 < r → (∀ a, Tendsto (Ω a) (𝓝[>] 0) (𝓝 0)) →
    (∀ i a, ∀ x ∈ K a, ∀ y ∈ K a, 0 < ‖x-y‖ → ‖x-y‖ < r →
      ‖fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x -
        fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) y‖ ≤ Ω a ‖x-y‖) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ |b| ≤ L ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      solution n hw hχ ψ f b ∧ (∀ u c, solution n hw hχ u f c → ψ = u ∧ b = c) ∧
      EllipticWindow J ωg κ ψ ∧
      (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E ψ (p a)) x) ∧
      ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (localPotential E ψ (p a))) x -
          fderiv ℝ (fderiv ℝ (localPotential E ψ (p a))) y‖ ≤ Ω a ‖x-y‖ :=
  solution_ascoli_modulus (ι := ι) hd hJ hw hχ D
