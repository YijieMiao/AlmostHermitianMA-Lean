module

public import MAKH.MainTorus
public import MAKH.TraceBootstrapResidual

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ


open MAKH.TraceBootstrap
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

/-- Smoothness of the data follows from the top-power equation and
smoothness of the admissible potential. No data regularity is assumed. -/
theorem smooth_data_of_equation {φ F : Torus n → ℝ} {b : ℝ}
    (hφ : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ)
    (he : ∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n)
    (hp : ∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X))
    (ht : ∀ p, trace (omega φ p) ≤ T) :
    ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ F := by
  obtain ⟨e,W,_,_,_,_,h⟩ := frozen_coordinates n
  let u := φ ∘ project ∘ e
  have hu : ContDiff ℝ ∞ u := ((smooth_cover _).mp hφ).comp e.contDiff
  let a : Vₙ → Boot.Data Vₙ Vₙ := fun x => (x,0,fderiv ℝ (fderiv ℝ u) x)
  have ha : ContDiff ℝ ∞ a :=
    contDiff_id.prodMk (contDiff_const.prodMk
      ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)))
  let D : Vₙ → Matrix (Fin n) (Fin n) ℂ := fun _ => 1
  let L : Vₙ → (Vₙ →L[ℝ] ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun _ => 0
  let f := residual e₀ D L (fun _ => W) (fun _ => b)
  have hf (x : Vₙ) : ContDiffAt ℝ ∞ f (a x) := by
    refine residual_smooth e₀ (D:=D) (L:=L) (W:=fun _ => W) (f:=fun _ => b) (q:=a x)
      contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const ?_
    simp only [D,L,_root_.zero_apply,add_zero]
    exact (h hφ he hp ht x).1
  have hc : ContDiff ℝ ∞ (f ∘ a) := contDiff_iff_contDiffAt.mpr fun x =>
    (hf x).comp _ ha.contDiffAt
  have hfe : f ∘ a = F ∘ project ∘ e := by
    funext x
    simp only [f,TraceBootstrap.residual,D,L,_root_.zero_apply,add_zero,Function.comp_apply,a]
    change Real.log (1 + Frozen.project W (Frozen.hessian e₀ u x)).det.re - b = _
    rw [(h hφ he hp ht x).2.1,Real.log_exp,add_sub_cancel_right]
  rw [smooth_cover]
  rw [hfe] at hc
  simpa only [Function.comp_assoc,Function.comp_def,e.apply_symm_apply] using hc.comp e.symm.contDiff

/-- The criterion in Corollary 5.2, quantifying over all data compatible
with smooth potentials. -/
theorem prescribed_trace_no_data_smooth_iff (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T) :
    (∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → hessSup φ ≤ C) ↔
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) := by
  rw [← prescribed_trace_iff hn hr hm hq hz hk ht]
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun φ F b hφ _ => hC φ F b hφ⟩
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro φ F b hφ hn' he hp hf ho htr
    exact hC φ F b hφ (smooth_data_of_equation hφ he hp htr) hn' he hp hf ho htr

end MAKH.Flat
