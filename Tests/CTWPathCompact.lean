module

import MAKH

noncomputable section

open MAKH MAKH.CTW
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

example
    {u : ℕ → E → F} (hK : Convex ℝ K)
    (hd : ∀ i, ∀ x ∈ K, DifferentiableAt ℝ (u i) x)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (u i) x‖ ≤ C) :
    UniformEquicontinuous (fun i (x : K) ↦ u i x) :=
  derivative_family_equicontinuous hK hd hc hb

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

example {u : ℕ → E → F} {v : E → F}
    (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i) x)
    (ht : ∀ x ∈ interior K, Tendsto (fun i ↦ u i x) atTop (𝓝 (v x)))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ (k+1) (u i) x‖ ≤ C) :
    ContDiffOn ℝ ∞ v (interior K) :=
  smooth_of_bounds hc hv hs ht hb
