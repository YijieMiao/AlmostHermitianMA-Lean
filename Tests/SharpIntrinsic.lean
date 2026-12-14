module

import MAKH

open MAKH MAKH.Sharp MAKH.AH Bundle Set Metric
open scoped Manifold NNReal ContDiff

variable {m n : ℕ}

example {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
    [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m+1)))
      (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
    [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
    {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
    {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (p : M) :
    let V := EuclideanSpace ℝ (Fin (m+1))
    ∃ r₀ : ℝ, 0 < r₀ ∧ closedBall (chartAt V p p) r₀ ⊆ (chartAt V p).target ∧
    ∀ R : ℝ, 0 < R → R ≤ r₀ →
    ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ (K : ℝ) (B L H : ℝ≥0),
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ D : ℝ≥0,
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 3 φ → (∀ x, |F x| ≤ K) → HolderWith B α F →
      let U := closedBall (chartAt V p p) R
      let u := localPotential V φ p
      (∀ z ∈ U, ‖fderiv ℝ u z‖ ≤ L) →
      (∀ z ∈ U, ‖Jet.d2 u z‖ ≤ H) →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ρ → ‖Jet.d2 u x - Jet.d2 u y‖ < t) →
      HolderOnWith D α (Jet.d2 u) (closedBall (chartAt V p p) (R/2)) :=
  exact_intrinsic hd hJ hw hχ p
