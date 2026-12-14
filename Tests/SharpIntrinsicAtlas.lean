module

import MAKH

open MAKH MAKH.Sharp MAKH.AH MAKH.Chart Bundle Set Metric
open scoped Manifold NNReal ContDiff

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))

example {M : Type*} [MetricSpace M] [ChartedSpace V M]
    [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℝ,V) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
    [IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
    [IsRiemannianManifold 𝓘(ℝ,V) M]
    {J : EndField V M} {ωg χ : TwoField V M}
    (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    (∀ x, closedBall (chartAt V x x) (r x) ⊆ (chartAt V x).target) ∧
    let p := fun x : s ↦ x.val
    let U := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val)
    let A := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val/2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p A ∧
    ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ (K : ℝ) (B L H : ℝ≥0),
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 3 φ → (∀ x, |F x| ≤ K) → HolderWith B α F →
      let u := fun a ↦ localPotential V φ (p a)
      (∀ a, ∀ z ∈ U a, ‖fderiv ℝ (u a) z‖ ≤ L) →
      (∀ a, ∀ z ∈ U a, ‖Jet.d2 (u a) z‖ ≤ H) →
      (∀ a, ∀ x ∈ U a, ∀ y ∈ U a, dist x y ≤ ρ → ‖Jet.d2 (u a) x - Jet.d2 (u a) y‖ < t) →
      |b| + chartHolder p A e α φ ≤ C ∧
      (∀ a, ∀ x ∈ A a, JetBound C (u a) x) ∧
      ∀ a j k, ∀ x ∈ A a, ∀ y ∈ A a, x ≠ y →
        partialHolderQuotient α (u a) (e j) (e k) x y ≤ C :=
  exact_intrinsic_atlas hd hJ hw hχ
