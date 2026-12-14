module

import MAKH

open Filter Topology Set MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {τ : Type*} [Fintype τ] {α γ : ℝ} {U : Set E}

example (e : OrthonormalBasis τ ℝ E) (u : E → ℝ) (C : τ → τ → ℝ)
    {x y : E} (hne : x ≠ y)
    (h : ∀ j k, partialHolderQuotient α u (e j) (e k) x y ≤ C j k) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      (∑ j, ∑ k, C j k) * ‖x - y‖ ^ α :=
  second_modulus_of_partials e u C hne h

example (h : 0 < α) (A : ℝ) :
    Tendsto (fun t : ℝ ↦ A * t ^ α) (𝓝[>] 0) (𝓝 0) :=
  power_modulus h A

example (u : ℕ → E → ℝ) (w : E → ℝ) (hγ : 0 < γ) (hγα : γ < α)
    (hu : ∀ i, ∀ z ∈ U, ContDiffAt ℝ 2 (u i) z)
    (hw : ∀ z ∈ U, ContDiffAt ℝ 2 w z)
    (hlim : TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u i)))
      (fderiv ℝ (fderiv ℝ w)) atTop U) (X Y : E) (C : ℝ)
    (h : ∀ i, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → partialHolderQuotient α (u i) X Y x y ≤ C) :
    Tendsto (fun i ↦ partialHolderSeminorm γ (u i - w) X Y U) atTop (𝓝 0) :=
  smaller_partial_limit hγ hγα hu hw hlim X Y h
