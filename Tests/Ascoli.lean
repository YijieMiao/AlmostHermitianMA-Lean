module

import MAKH

open Filter Topology Set MAKH.Chart

variable {ι X Y : Type*} [Finite ι] [MetricSpace X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {b : ℕ → ℝ} {B C : ℝ}

example (K : ι → Set X) (f : ℕ → ι → X → Y) (hK : ∀ a, IsCompact (K a))
    (hb : ∀ i, |b i| ≤ B) (hf : ∀ i a, ∀ x ∈ K a, ‖f i a x‖ ≤ C)
    (he : ∀ a, UniformEquicontinuous (fun i (x : K a) ↦ f i a x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ c : ℝ, Tendsto (b ∘ σ) atTop (𝓝 c) ∧
      ∃ g : ι → X → Y, ∀ a, TendstoUniformlyOn (fun i ↦ f (σ i) a) (g a) atTop (K a) :=
  finite_ascoli hK hb hf he

example (f : ℕ → E → Y) (K : Set E) (r : ℝ) (ω : ℝ → ℝ) (hr : 0 < r)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ i, ∀ x ∈ K, ∀ y ∈ K, 0 < ‖x - y‖ → ‖x - y‖ < r →
      ‖f i x - f i y‖ ≤ ω ‖x - y‖) :
    UniformEquicontinuous (fun i (x : K) ↦ f i x) :=
  uniform_of_modulus hr hω h

example (u : E → ℝ) (z : E) :
    JetBound C u z ↔ ‖u z‖ ≤ C ∧ ‖fderiv ℝ u z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C :=
  Iff.rfl

example (K : ι → Set E) (u : ℕ → ι → E → ℝ)
    (hk : ∀ a, IsCompact (K a)) (hc : ∀ a, Convex ℝ (K a))
    (hs : ∀ i a, ∀ x ∈ K a, ContDiffAt ℝ 2 (u i a) x)
    (hb : ∀ i, |b i| ≤ B) (hC : 0 ≤ C) (hu : ∀ i a, ∀ x ∈ K a, JetBound C (u i a) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (u i a)) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ c : ℝ, Tendsto (b ∘ σ) atTop (𝓝 c) ∧
      ∀ a, ∃ v P Q,
        TendstoUniformlyOn (fun i ↦ u (σ i) a) v atTop (K a) ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (u (σ i) a)) P atTop (K a) ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u (σ i) a))) Q atTop (K a) :=
  jet_ascoli hk hc hs hb hC hu he
