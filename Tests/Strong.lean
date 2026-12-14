module

import MAKH

open MAKH MAKH.Strong Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (ε a : ℝ) (y z : E) :
    HasFDerivAt (barrier ε a y) ((-2*a*barrier ε a y z) • innerSL ℝ (z-y)) z :=
  barrier_gradient ε a y z

example (ε a : ℝ) (y z : E) :
    HasFDerivAt (fderiv ℝ (barrier ε a y))
      ((2*a*barrier ε a y z) • ((2*a) • radial (z-y) - metricTensor)) z :=
  barrier_hessian ε a y z

variable [FiniteDimensional ℝ E] {s : Set E} {u : E → ℝ} {l L B : ℝ}

example (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) (hl : 0 < l)
    (hpde : ∀ z ∈ s, SubsolutionAt u l L B z) (x : E) (hx : x ∈ s)
    (hmax : ∀ z ∈ s, u z ≤ u x) :
    ∀ᶠ z in 𝓝 x, z ∈ s ∧ u z = u x :=
  maximum_neighborhood hs hu hl hpde hx hmax

-- The operator is supplied directly, without a packaged subsolution.
example (hs : IsOpen s) (hc : IsPreconnected s) (hu : ContDiffOn ℝ 2 u s)
    (A : E → (E →L[ℝ] E →L[ℝ] ℝ) →ₗ[ℝ] ℝ) (b : E → E) (hl : 0 < l)
    (hmono : ∀ z ∈ s, ∀ H : E →L[ℝ] E →L[ℝ] ℝ, (∀ v, H v v ≤ 0) → A z H ≤ 0)
    (hell : ∀ z ∈ s, ∀ v : E, l * ‖v‖ ^ 2 ≤ A z (radial v))
    (htr : ∀ z ∈ s, A z metricTensor ≤ L) (hb : ∀ z ∈ s, ‖b z‖ ≤ B)
    (hpde : ∀ z ∈ s, 0 ≤ A z (fderiv ℝ (fderiv ℝ u) z) + fderiv ℝ u z (b z))
    (x : E) (hx : x ∈ s) (hmax : ∀ z ∈ s, u z ≤ u x) :
    ∀ y ∈ s, u y = u x :=
  strong_maximum hs hc hu hl
    (fun z hz ↦ ⟨A z, b z, hmono z hz, hell z hz, htr z hz, hb z hz, hpde z hz⟩) hx hmax
