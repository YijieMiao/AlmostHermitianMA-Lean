module

import MAKH

open Filter Topology Set MAKH MAKH.AH MAKH.Chart
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (x : E) (T : E → E) (f g : ℕ → E → ℝ) (u v : E → ℝ)
    (hT : ContDiffAt ℝ 2 T x) (hf : ∀ i, ContDiffAt ℝ 2 (f i) (T x))
    (hu : ContDiffAt ℝ 2 u (T x))
    (hg : ∀ i, g i =ᶠ[𝓝 x] f i ∘ T) (hv : v =ᶠ[𝓝 x] u ∘ T)
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (f i) (T x)) atTop (𝓝 (fderiv ℝ u (T x))))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (f i)) (T x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ u) (T x)))) :
    Tendsto (fun i ↦ fderiv ℝ (g i) x) atTop (𝓝 (fderiv ℝ v x)) ∧
    Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (g i)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x)) :=
  derivatives_change_limit hT hf hu hg hv h₁ h₂

example {M ι : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {u : M → ℝ}
    (h : ChartConvergence p K φ u) (hK : CoordinateCover p K)
    (hs : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (φ i))
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 u) (x : M) :
    Tendsto (fun i ↦ fderiv ℝ (localPotential E (φ i) x) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (localPotential E u x) (chartAt E x x))) ∧
    Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x)) (chartAt E x x)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (localPotential E u x)) (chartAt E x x))) :=
  h.center hK hs hu x
