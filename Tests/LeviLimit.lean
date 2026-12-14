module

import MAKH

noncomputable section
open MAKH.Chart Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℕ → E → ℝ} {v : E → ℝ} {x : E} {J : E → E →L[ℝ] E} {U : Set E}

example (hu : ∀ i, ContDiffAt ℝ 2 (u i) x) (hv : ContDiffAt ℝ 2 v x)
    (hJ : DifferentiableAt ℝ J x)
    (h₁ : Tendsto (fun i ↦ fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ v x)))
    (h₂ : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x))) (X Y : E) :
    Tendsto (fun i ↦ complexHessian J (u i) x X Y) atTop (𝓝 (complexHessian J v x X Y)) :=
  complexHessian_limit hu hv hJ h₁ h₂ X Y

example (ho : IsOpen U) (hu : ∀ i, ContDiffOn ℝ 2 (u i) U)
    (h₀ : ∀ y ∈ U, Tendsto (fun i ↦ u i y) atTop (𝓝 (v y)))
    (p : E → E →L[ℝ] ℝ) (q : E → E →L[ℝ] E →L[ℝ] ℝ)
    (h₁ : TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (u i)) p atTop U)
    (h₂ : TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u i))) q atTop U) :
    ContDiffOn ℝ 2 v U ∧ Set.EqOn (fderiv ℝ v) p U ∧ Set.EqOn (fderiv ℝ (fderiv ℝ v)) q U :=
  identify_jet_limits ho hu h₀ h₁ h₂

variable (h₂ : ∀ y ∈ U, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (u i)) y) atTop
    (𝓝 (fderiv ℝ (fderiv ℝ v) y)))

include h₂

example (α : ℝ) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    Tendsto (fun i ↦ ‖fderiv ℝ (fderiv ℝ (u i)) x - fderiv ℝ (fderiv ℝ (u i)) y‖ / ‖x-y‖ ^ α)
      atTop (𝓝 (‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ / ‖x-y‖ ^ α)) :=
  secondHolderQuotient_limit α h₂ hx hy

example {α C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → secondHolderQuotient α (u i) x y ≤ C) :
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → secondHolderQuotient α v x y ≤ C) ∧
      sSup {r | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ secondHolderQuotient α v x y = r} ≤ C :=
  secondHolder_limit hC h₂ h

example (Ω : ℝ → ℝ)
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ (u i)) x -
      fderiv ℝ (fderiv ℝ (u i)) y‖ ≤ Ω ‖x - y‖) (x : E) (hx : x ∈ U) (y : E) (hy : y ∈ U) :
    ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ Ω ‖x - y‖ :=
  secondModulus_limit Ω h₂ h x hx y hy
