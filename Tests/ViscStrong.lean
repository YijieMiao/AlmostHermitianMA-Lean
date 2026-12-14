module

import MAKH

open MAKH MAKH.Strong Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {u : E → ℝ} {l L B : ℝ}

example {z : E} :
    UpperAt u l L B z ↔
      ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → q z = u z →
        (∀ᶠ y in 𝓝 z, u y ≤ q y) → SubsolutionAt q l L B z :=
  upperAt_iff_touch

example {z : E} (hu : ContDiffAt ℝ 2 u z) :
    (∀ q : E → ℝ, ContDiffAt ℝ 2 q z → IsLocalMax (u-q) z →
      SubsolutionAt q l L B z) ↔ SubsolutionAt u l L B z :=
  upperAt_iff_of_contDiffAt hu

variable [FiniteDimensional ℝ E]

example (hs : IsOpen s) (hc : IsPreconnected s) (hu : ContinuousOn u s) (hl : 0 < l)
    (hpde : ∀ z ∈ s, ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → IsLocalMax (u-q) z →
      SubsolutionAt q l L B z)
    {x : E} (hx : x ∈ s) (hmax : ∀ y ∈ s, u y ≤ u x) :
    ∀ y ∈ s, u y = u x :=
  visc_strong_maximum hs hc hu hl hpde hx hmax

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]

example {f : M → ℝ} (hf : Continuous f)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContinuousOn (localPotential E f p) s ∧ 0 < l ∧
      ∀ z ∈ s, UpperAt (localPotential E f p) l L B z)
    {x : M} (hx : ∀ y, f y ≤ f x) : ∀ y, f y = f x :=
  visc_maximum_manifold hf hc hx

example [CompactSpace M] [Nonempty M] {φ v : M → ℝ} (hφ : Continuous φ) (hv : Continuous v)
    (hnφ : sSup (range φ) = 0) (hnv : sSup (range v) = 0)
    (hc : ∀ p : M, ∃ (s : Set E) (l L B : ℝ), IsOpen s ∧ chartAt E p p ∈ s ∧
      ContinuousOn (localPotential E (φ-v) p) s ∧ 0 < l ∧
      ∀ z ∈ s, UpperAt (localPotential E (φ-v) p) l L B z) :
    φ = v :=
  visc_normalized_unique hφ hv hnφ hnv hc
