module

import DiniEndpoint.ABTheorems
import Mathlib.Util.AssertNoSorry

/-! The two entry points must elaborate directly under the paper's
hypotheses. In particular the tests supply no comparison or cutoff data. -/

assert_no_sorry MAKH.AB.theorem_A
assert_no_sorry MAKH.AB.theorem_B
assert_no_sorry MAKH.AB.smooth_comparison
assert_no_sorry MAKH.AB.Auxiliary.graph_bounds
assert_no_sorry MAKH.AB.build_cutoffs
assert_no_sorry MAKH.AB.theorem_B_nonDini

open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {A R K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1) :
    (∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        ReferenceBounds J ωg χ B u ∧
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖) ∧
    ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
      ∀ S : Set V, IsCompact S → S ⊆ e.target →
      ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S,
          ‖Jet.d2 (u ∘ e.symm) x - Jet.d2 (u ∘ e.symm) y‖ ≤ m (dist x y) :=
  theorem_A hd hn hJ hw hχ hg hA hR hΩ hnn hi

example
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀)) :
    (DiniAt Ω r₀ 1 ↔ ∃ T : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (DiniAt Ω r₀ 1 ↔ ∃ H : ℝ, ∀ u F b, solution n hw hχ u F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ u → (∀ x, |F x| ≤ K) → IsDataModulus F Ω r₀ →
      hessianSup (E:=V) u ≤ H) ∧
    (DiniAt Ω r₀ 1 ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) ∧
    (¬ DiniAt Ω r₀ 1 → ∀ o : M, SharpSequence n hw hχ K r₀ Ω o) :=
  theorem_B hd hn hJ hw hχ hg hK hr hm hc hz hΩ

end MAKH.AB
