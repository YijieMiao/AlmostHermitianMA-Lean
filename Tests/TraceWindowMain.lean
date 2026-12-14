module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Strong Bundle Filter Topology Metric Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open MAKH.Chart MAKH.Mollify
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}


example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T) :
    (∃ C : ℝ, 0 < C ∧
      (∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∃ u b, solution n hw hχ u F b ∧
          (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
          (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b)) ∧
      (∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∃! τ, TraceDensity n hw hχ u τ ∧
          |b| + (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=V) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖)) ∧
    ∀ (q : M) (S : Set V), IsCompact S → S ⊆ (chartAt V q).target →
      ∃ (r : ℝ) (m : ℝ → ℝ), 0 < r ∧ Monotone m ∧ m 0 = 0 ∧
        Tendsto m (𝓝[>] 0) (𝓝 0) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u q)) x -
            fderiv ℝ (fderiv ℝ (localPotential V u q)) y‖ ≤ m ‖x-y‖ :=
  MAKH.Frozen.root_dini_uniform hd hn hJ hw hχ hg hA hR hΩ hnn hi hex htrace

assert_no_sorry MAKH.Frozen.covariant_of_chart
#print axioms MAKH.Frozen.covariant_of_chart
assert_no_sorry MAKH.Frozen.covariant_of_jets
#print axioms MAKH.Frozen.covariant_of_jets
assert_no_sorry MAKH.Frozen.root_dini_bound
#print axioms MAKH.Frozen.root_dini_bound
assert_no_sorry MAKH.Frozen.root_dini_compact
#print axioms MAKH.Frozen.root_dini_compact
assert_no_sorry MAKH.Frozen.root_dini_uniform
#print axioms MAKH.Frozen.root_dini_uniform
