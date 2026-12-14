module

import MAKH

open Set MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set E} {C α : ℝ}

example (v : E → ℝ) (z : E) (hz : z ∈ closure U) (hv : ContDiffAt ℝ 2 v z)
    (h : ∀ y ∈ U, JetBound C v y) : JetBound C v z :=
  jet_bound_closure hz hv h

example {Y : Type*} [NormedAddCommGroup Y] (v : E → Y)
    (hα : 0 < α) (hv : ∀ z ∈ closure U, ContinuousAt v z)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ‖v x - v y‖ ≤ C * ‖x-y‖ ^ α) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, ‖v x - v y‖ ≤ C * ‖x-y‖ ^ α :=
  power_bound_closure hα hv h

example {ι M : Type*} [TopologicalSpace M] [ChartedSpace E M] {p : ι → M} {K : ι → Set E}
    (h : CoordinateCover p K) :
    CoordinateCover p (fun a ↦ closure (interior (K a))) ∧
    ∀ a, interior (closure (interior (K a))) = interior (K a) :=
  h.closed_interiors
