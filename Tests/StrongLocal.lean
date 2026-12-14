module

import MAKH

open MAKH MAKH.Strong MAKH.Chart MAKH.Intrinsic Module Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}

variable {s : Set E} {J : E → E →L[ℝ] E} {ω : E → Tensor E} {u v : E → ℝ}

example (z X Y : E) : localForm J ω u z X Y = ω z X Y + complexHessian J u z X Y :=
  localForm_apply z X Y

example (hd : finrank ℝ E = 2*n) (hs : IsOpen s) (h : EqualVolumeOn n s J ω u v)
    {x : E} (hx : x ∈ s) :
    ∃ (t : Set E) (l L B : ℝ), IsOpen t ∧ x ∈ t ∧ ContDiffOn ℝ 2 (u-v) t ∧ 0 < l ∧
      ∀ z ∈ t, SubsolutionAt (u-v) l L B z :=
  local_comparison hd hs h hx

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
    [ConnectedSpace M] {φ ψ : M → ℝ}

-- The final statement uses separate nonlinear top-power equations, making
-- the shared right hand side explicit. No ellipticity data are supplied.
example (hd : finrank ℝ E = 2*n)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hnφ : sSup (range φ) = 0) (hnψ : sSup (range ψ) = 0)
    (he : ∀ p : M, ∃ (J : E → E →L[ℝ] E) (ω χ : E → Tensor E) (F : E → ℝ) (b : ℝ),
      let s := (chartAt E p).target
      let a := localPotential E φ p
      let c := localPotential E ψ p
      ContDiffOn ℝ 1 J s ∧ ContinuousOn ω s ∧
      ContDiffOn ℝ 2 a s ∧ ContDiffOn ℝ 2 c s ∧
      (∀ z ∈ s, ∀ X, J z (J z X) = -X) ∧
      (∀ z ∈ s, ∀ X Y, ω z (J z X) (J z Y) = ω z X Y) ∧
      (∀ z ∈ s, ∀ X, X ≠ 0 → 0 < localForm J ω a z X (J z X)) ∧
      (∀ z ∈ s, ∀ X, X ≠ 0 → 0 < localForm J ω c z X (J z X)) ∧
      ∃ (hs : ∀ z ∈ s, ∀ X Y, ω z X Y = -ω z Y X)
        (hχ : ∀ z ∈ s, ∀ X Y, χ z X Y = -χ z Y X), ∀ z (hz : z ∈ s),
        realWedge (localForm J ω a z) (localForm_skew (hs z hz)) ^ n =
          Real.exp (F z + b) • realWedge (χ z) (hχ z hz) ^ n ∧
        realWedge (localForm J ω c z) (localForm_skew (hs z hz)) ^ n =
          Real.exp (F z + b) • realWedge (χ z) (hχ z hz) ^ n) :
    φ = ψ := by
  apply normalized_unique_of_forms hd hφ hψ hnφ hnψ
  intro p
  obtain ⟨J,ω,χ,F,b,hJ,hω,hu,hv,hjj,ht,hA,hB,hs,hχ,he⟩ := he p
  exact ⟨_, J, ω, (chartAt E p).open_target, (chartAt E p).map_source
    (mem_chart_source E p), Set.Subset.rfl, hJ, hω, hu, hv, hjj, ht, hA, hB, hs,
    fun z hz ↦ (he z hz).1.trans (he z hz).2.symm⟩
