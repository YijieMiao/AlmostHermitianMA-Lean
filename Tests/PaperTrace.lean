module

import MAKH.PaperTrace
import Mathlib.Util.AssertNoSorry

assert_no_sorry MAKH.PaperOne.trace_iff_mixed_power
#print axioms MAKH.PaperOne.trace_iff_mixed_power
assert_no_sorry MAKH.PaperOne.theorem_1_3_prescribed_trace
#print axioms MAKH.PaperOne.theorem_1_3_prescribed_trace

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open MAKH.CTW MAKH.Intrinsic MAKH.Chart
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.PaperOne

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

example (hd : finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (K : Set V) (hK : IsCompact K) (ht : K ⊆ e.target) :
    ∃ m : ℝ → ℝ, Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R →
      (∀ z, (n : ℝ) • (realWedge (atCenter χ z) (center_skew hχ z) ^ (n-1) *
        realWedge (potentialForm φ (inFrame J) (atCenter ωg) z)
          (potentialForm_skew φ _ _ z (center_skew hw z))) =
        τ z • realWedge (atCenter χ z) (center_skew hχ z) ^ n) →
      (⨆ z, τ z) ≤ T → ∀ x ∈ K, ∀ y ∈ K,
        ‖Jet.d2 (φ ∘ e.symm) x - Jet.d2 (φ ∘ e.symm) y‖ ≤ m (dist x y) := by
  obtain ⟨m,hm,h0,hlim,h⟩ :=
    ((theorem_1_3_prescribed_trace hd hn hJ hw hχ hg).1 R A T Ω hi).2 e he K hK ht
  exact ⟨m,hm,h0,hlim,fun φ F b τ hs hφ hF hΩ hτ =>
    h φ F b τ hs hφ hF hΩ ((trace_iff_mixed_power hd hJ hw hχ φ τ).mpr hτ)⟩

end MAKH.PaperOne
