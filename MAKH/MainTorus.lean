module

public import MAKH.Torus
public import MAKH.FlatBound
public import MAKH.AccelFlat
public import MAKH.PeriodicEstimate

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ

set_option maxHeartbeats 2000000 in
/-- Corollary 5.2. The same flat distance, exterior power, real Hessian
and trace are used for both implications. -/
theorem prescribed_trace_iff (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T) :
    (∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ F → sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → hessSup φ ≤ C) ↔
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) := by
  refine ⟨dini_necessary hn hr hm hq hz hk ht,?_⟩
  intro hi
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e,W,_,_,_,hw,hcoord⟩ := frozen_coordinates n
  obtain ⟨P,hP,hd,hbounds⟩ := cover_bounds e
  have hT := lt_of_le_of_lt (Nat.cast_nonneg n) ht
  obtain ⟨C,hC⟩ := Frozen.periodic_estimate e₀ W hw hk hr hT hP hm hz hi
  refine ⟨P*C,?_⟩
  intro φ F b hφ _ _ he hp hf hmod htr
  obtain ⟨hu,H,_,hH,hg,hh⟩ := hbounds φ hφ
  let u := φ ∘ project ∘ e
  let f := F ∘ project ∘ e
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφ.continuous.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hφ.continuous.continuousOn
  have hmin : IsLocalMin u (e.symm (sectionVec x)) := by
    filter_upwards with z
    simpa only [u,Function.comp_apply,e.apply_symm_apply,project_section] using
      (show φ x ≤ φ (project (e z)) from hx (mem_univ _))
  have hmax : IsLocalMax u (e.symm (sectionVec y)) := by
    filter_upwards with z
    simpa only [u,Function.comp_apply,e.apply_symm_apply,project_section] using
      (show φ (project (e z)) ≤ φ y from hy (mem_univ _))
  have hΩ (z w : Vₙ) (t : ℝ) (ht : t ∈ Icc 0 r₀) (h : P*‖z-w‖ ≤ t) :
      |f z - f w| ≤ Ω t := by
    have hlo := (hd z w).trans h
    have hle := hlo.trans ht.2
    exact (hmod _ _ hle).trans (hm ⟨Real.sqrt_nonneg _,hle⟩ ht hlo)
  exact hh.trans (mul_le_mul_of_nonneg_left (hC u f b H (hu.of_le (by simp)) ⟨_,hmin⟩
    ⟨_,hmax⟩ (fun _ => hf _) hΩ (hcoord hφ he hp htr) hH hg) hP.le)

end MAKH.Flat
