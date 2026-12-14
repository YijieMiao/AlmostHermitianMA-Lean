module

import MAKH

open MAKH MAKH.Strong Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (u : E → ℝ) (z : E)
    (h : 0 ≤ ∑ i, fderiv ℝ (fderiv ℝ u) z (e i) (e i)) :
    SubsolutionAt u 1 (Fintype.card ι) 0 z :=
  SubsolutionAt.of_laplacian e h

variable [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [PreconnectedSpace M]

example {f : M → ℝ} (hf : Continuous f)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContDiffOn ℝ 2 (localPotential E f p) s ∧ 0 < l ∧
      ∀ z ∈ s, SubsolutionAt (localPotential E f p) l L B z)
    {x : M} (hx : ∀ y, f y ≤ f x) :
    ∀ y, f y = f x :=
  maximum_manifold hf hc hx

example [CompactSpace M] [Nonempty M] {φ v : M → ℝ} (hφ : Continuous φ) (hv : Continuous v)
    (hnφ : sSup (range φ) = 0) (hnv : sSup (range v) = 0)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContDiffOn ℝ 2 (localPotential E (φ-v) p) s ∧ 0 < l ∧
      ∀ z ∈ s, SubsolutionAt (localPotential E (φ-v) p) l L B z) :
    φ = v :=
  normalized_unique hφ hv hnφ hnv hc
