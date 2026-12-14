module

import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH.Manuscript Filter Topology Set

-- The public entry point must expose the new estimates.
assert_no_sorry MAKH.Manuscript.contact_radius
assert_no_sorry MAKH.Manuscript.no_cost_loss
assert_no_sorry MAKH.Manuscript.flat_cost_slope
assert_no_sorry MAKH.Manuscript.flat_radius
assert_no_sorry MAKH.Manuscript.column_sum
assert_no_sorry MAKH.Manuscript.common_modulus
assert_no_sorry MAKH.Manuscript.modulus_on_compact
assert_no_sorry MAKH.Manuscript.recover_mean
assert_no_sorry MAKH.TraceForward.bounded_equicontinuous_precomp
assert_no_sorry MAKH.TraceForward.pullback_modulus
assert_no_sorry MAKH.PaperOne.root_dini_pullback_modulus
assert_no_sorry MAKH.PaperOne.root_dini_chart_modulus

-- Use the radius bound itself, including zero cost.
example {γ ρ B s : ℝ} (hg : 0 < γ) (hb : 0 ≤ B) (hr : 0 ≤ ρ)
    (hs : 0 ≤ s) (hu : s ≤ (1 + B)*ρ^2)
    (hsmall : (Real.sqrt (1+B)*ρ) ^ γ ≤ 1/(2+γ)) :
    1/2 ≤ deriv (fun t : ℝ => t - t ^ (1 + γ/2)) s := by
  obtain ⟨h,hl,_⟩ := flat_radius hg hb hr hs hu hsmall
  rw [h.deriv]
  exact hl

-- Coordinate Hessians live in a normed space of continuous bilinear maps.
-- A common modulus must be chosen before the two points or the solution.
example {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V)
    (H : ι → V → V →L[ℝ] V →L[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ i x, x ∈ K → ‖H i x‖ ≤ B)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → dist x y ≤ δ → ‖H i x - H i y‖ < ε) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → ‖H i x - H i y‖ ≤ m ‖x-y‖ := by
  obtain ⟨m,hm,h0,ht,_,hp⟩ := common_modulus K H hb hu he
  refine ⟨m,hm,h0,ht,?_⟩
  intro i x hx y hy
  rw [← dist_eq_norm]
  exact hp i x hx y hy

open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
open MAKH MAKH.PaperOne

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {A R : ℝ} {Ω : ℝ → ℝ}

-- Theorem 1.2. The modulus precedes the solution and both points.
example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (S : Set V) (hs : IsCompact S) (ht : S ⊆ e.target) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
          fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖ :=
  root_dini_chart_modulus hd hn hJ hw hχ hg hA hR hΩ hnn hi e he S hs ht

-- Theorem 1.3(1). Specialize the pullback to the inverse chart.
example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (K : Set V) (hK : IsCompact K) (ht : K ⊆ e.target) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ K, ∀ y ∈ K,
        ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ ≤ m (dist x y) :=
  TraceForward.pullback_modulus hd hn hJ hw hχ hg R A T Ω hi e.symm K hK
    (fun _ hz => (contMDiffAt_symm_of_mem_maximalAtlas he (ht hz)).of_le (by simp))
