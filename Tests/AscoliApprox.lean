module

import MAKH

open Set MAKH MAKH.Chart MAKH.AH MAKH.Intrinsic Bundle
open scoped Manifold ContDiff

variable {ι τ : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {p : ι → M} {K : ι → Set E} {u : M → ℝ} {C : ℝ}

example : chartC2 p K u = sSup {r | ∃ a, ∃ z ∈ interior (K a),
    let v := localPotential E u (p a)
    ‖v z‖ + ‖fderiv ℝ v z‖ + ‖fderiv ℝ (fderiv ℝ v) z‖ = r} := rfl

example [Fintype ι] [Fintype τ] (e : OrthonormalBasis τ ℝ E) (α : ℝ) :
    chartHolder p K e α u = chartC2 p K u +
      ∑ a, ∑ j, ∑ k, partialHolderSeminorm α (localPotential E u (p a)) (e j) (e k)
        (interior (K a)) := rfl

example (h : 0 ≤ C) (hu : ∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential E u (p a)) x) :
    chartC2 p K u ≤ 3*C := chartC2_le h hu

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}

example : ReferenceBounds J ωg χ C u ↔
    ∀ x X, let Y := inFrame J x (chartAt E x x) X
      C⁻¹ * atCenter χ x X Y ≤ potentialForm u (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm u (inFrame J) (atCenter ωg) x X Y ≤ C * atCenter χ x X Y := Iff.rfl

example [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ D ≥ L, ∀ v, EllipticWindow J ωg κ v → ReferenceBounds J ωg χ D v :=
  reference_of_window hJ hw hχ hκ
