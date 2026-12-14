module

import MAKH

open MAKH MAKH.Flat Set Filter MeasureTheory
open scoped Manifold ContDiff

-- Corollary 5.2, necessity. The bounds below use exactly the suprema in
-- the manuscript. The argument needs the bound only on a smooth subclass.
example {n : ℕ} (hn : 2 ≤ n) {Ω : ℝ → ℝ} {r₀ K T : ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (_hc : ContinuousOn Ω (Icc 0 r₀))
    (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hk : 0 < K) (ht : (n : ℝ) < T)
    (hbound : ∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ F → sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      sSup (range fun p ↦ |F p|) ≤ K →
      (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      sSup (range fun p ↦ trace (omega φ p)) ≤ T → hessSup φ ≤ C) :
    IntegrableOn (fun t ↦ Ω t / t) (Ioc 0 r₀) := by
  apply MAKH.Flat.dini_necessary hn hr hm hq hz hk ht
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, ?_⟩
  intro φ F b hφ hF hnorm heq hpos hK hmod hT
  exact hC φ F b hφ hF hnorm heq hpos
    (csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact hK p))
    hmod (csSup_le (range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact hT p))

-- The contradiction constructed in the proof also works for the full
-- solution class with no separate smoothness condition on F.
example {n : ℕ} (hn : 2 ≤ n) {Ω : ℝ → ℝ} {r₀ K T : ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (_hc : ContinuousOn Ω (Icc 0 r₀))
    (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hk : 0 < K) (ht : (n : ℝ) < T)
    (hbound : ∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ → sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → hessSup φ ≤ C) :
    IntegrableOn (fun t ↦ Ω t / t) (Ioc 0 r₀) := by
  apply MAKH.Flat.dini_necessary hn hr hm hq hz hk ht
  obtain ⟨C, hC⟩ := hbound
  exact ⟨C, fun φ F b hφ _ ↦ hC φ F b hφ⟩

-- The stronger existence assertion in the same intrinsic two-forms used for
-- arbitrary potentials. It verifies the simultaneous quantifier over K and T.
example {n : ℕ} (hn : 2 ≤ n) {Ω : ℝ → ℝ} {r₀ K T : ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (_hc : ContinuousOn Ω (Icc 0 r₀))
    (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t ↦ Ω t / t) (Ioc 0 r₀)) (hk : 0 < K) (ht : (n : ℝ) < T) :
    ∃ (φ F : ℕ → Torus n → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N, ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (φ N) ∧
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (F N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ p, asRealWedge (omegaBilinear (φ N) p) (omegaBilinear_skew (φ N) p) ^ n =
          Real.exp (F N p + 0) • asRealWedge (backgroundBilinear n) (by
            intro X Y
            rw [backgroundBilinear_apply, backgroundBilinear_apply, background_skew X Y]) ^ n ∧
          (∀ X : Cover n, X ≠ 0 → 0 < omega (φ N) p X (complexJ n X)) ∧
          (∀ X : Cover n, (1/2:ℝ) * background X (complexJ n X) ≤ omega (φ N) p X (complexJ n X) ∧
            omega (φ N) p X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X)) ∧
          (∀ q, flatDist p q ≤ r₀ → |F N p - F N q| ≤ Ω (flatDist p q)) ∧
          |F N p| ≤ K ∧ trace (omega (φ N) p) ≤ T ∧
          |φ N p| ≤ C ∧ gradSize (φ N) p ≤ Real.sqrt ((n:ℝ) * C ^ 2)) ∧
      Tendsto (fun N => hessSup (φ N)) atTop atTop := by
  obtain ⟨φ,F,C,hC,h,hlim⟩ := torus_controlled hn hr hm hq hz hd hk ht
  refine ⟨φ,F,C,hC,fun N ↦ ?_,hlim⟩
  obtain ⟨hφ,hF,hnorm,hp⟩ := h N
  exact ⟨hφ,hF,hnorm,fun p ↦ ⟨(exterior_equation_iff _ _ _).mp (hp p).1, (hp p).2.2⟩⟩
