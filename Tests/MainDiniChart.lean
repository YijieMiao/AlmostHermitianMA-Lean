module

import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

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


example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (γ : V → M) (S : Set V) (hs : IsCompact S)
    (hγ : ∀ z ∈ S, ContMDiffAt I₀ I₀ 2 γ z) :
    ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (u ∘ γ)) x - fderiv ℝ (fderiv ℝ (u ∘ γ)) y‖ ≤ m ‖x-y‖ :=
  root_dini_pullback hd hn hJ hw hχ hg hA hR hΩ hnn hi γ S hs hγ

example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (e : OpenPartialHomeomorph M V) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (S : Set V) (hs : IsCompact S) (ht : S ⊆ e.target) :
    ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
      Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
          fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖ :=
  root_dini_chart hd hn hJ hw hχ hg hA hR hΩ hnn hi e he S hs ht

end MAKH.PaperOne

assert_no_sorry MAKH.PaperOne.root_dini_pullback
#print axioms MAKH.PaperOne.root_dini_pullback
assert_no_sorry MAKH.PaperOne.root_dini_chart
#print axioms MAKH.PaperOne.root_dini_chart
