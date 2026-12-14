module

import MAKH
import Mathlib.Util.AssertNoSorry

open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology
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
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

example (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (K_F r₀ : ℝ) (Ω : ℝ → ℝ) (hK : 0 ≤ K_F) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (h0 : Ω 0 = 0) :
    (DiniAt Ω r₀ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω r₀ →
        |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) ≤ C) ∧
    (DiniAt Ω r₀ (1/2) →
      (∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω r₀ →
        (∃! w : (M → ℝ) × ℝ, solution n hw hχ w.1 F w.2) ∧
        (∀ u b, viscosity n hw hχ u F b ↔ solution n hw hχ u F b) ∧
        ∀ u b, solution n hw hχ u F b →
          ∃! τ, TraceDensity n hw hχ u τ ∧
            |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
              hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
      ∀ e : OpenPartialHomeomorph M V, e ∈ IsManifold.maximalAtlas I₀ ∞ M →
        ∀ S : Set V, IsCompact S → S ⊆ e.target →
        ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
          Tendsto m (𝓝[>] 0) (𝓝 0) ∧
          ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
            (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω r₀ →
            ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
              ‖fderiv ℝ (fderiv ℝ (u ∘ e.symm)) x -
                fderiv ℝ (fderiv ℝ (u ∘ e.symm)) y‖ ≤ m ‖x-y‖) :=
  MAKH.PaperOne.theorem_1_2 hd hn hJ hw hχ hg K_F r₀ Ω hK hr hm h0

assert_no_sorry MAKH.PaperOne.theorem_1_2
#print axioms MAKH.PaperOne.theorem_1_2
end MAKH.PaperOne
