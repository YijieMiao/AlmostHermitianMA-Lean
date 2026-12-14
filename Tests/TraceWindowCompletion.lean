module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Strong Bundle Filter Topology Metric Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open MAKH.Chart MAKH.Mollify
open scoped NNReal

section
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {p : ι → M} {K : ι → Set V}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}

example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K) (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1) :
    ∃ (κ B r : ℝ) (m : ℝ → ℝ), 0 < κ ∧ κ < 1 ∧ 0 < B ∧ 0 < r ∧
    Monotone m ∧ m 0 = 0 ∧ Tendsto m (𝓝[>] 0) (𝓝 0) ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      EllipticWindow J ωg κ φ ∧
      (∀ a, ∀ x ∈ K a, JetBound B (localPotential V φ (p a)) x) ∧
      ∀ a, ∀ x ∈ K a, ∀ y ∈ K a, ‖x-y‖ < r →
        ‖fderiv ℝ (fderiv ℝ (localPotential V φ (p a))) x -
          fderiv ℝ (fderiv ℝ (localPotential V φ (p a))) y‖ ≤ m ‖x-y‖ :=
  MAKH.Frozen.estimates_of_trace hd hn hJ hw hχ hg hK R A T Ω hi

example (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : CoordinateCover p K)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2))
    (hex : ∀ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G →
      ∃ u b, ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hχ u G b)
    (htrace : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G (scaled S Ω) (R/S) →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T) :
    ∃ (C r : ℝ) (m : ι → ℝ → ℝ), 0 < C ∧ 0 < r ∧
      (∀ a, Tendsto (m a) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∃ u b, solution n hw hχ u F b ∧
        (∀ v c, solution n hw hχ v F c → v = u ∧ c = b) ∧
        (∀ v c, viscosity n hw hχ v F c → v = u ∧ c = b) ∧
        |b| + chartC2 p K u ≤ C ∧ ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), 0 < ‖x-y‖ → ‖x-y‖ < r →
          ‖fderiv ℝ (fderiv ℝ (localPotential V u (p a))) x -
            fderiv ℝ (fderiv ℝ (localPotential V u (p a))) y‖ ≤ m a ‖x-y‖ :=
  MAKH.Frozen.root_dini_of_smooth_trace hd hn hJ hw hχ hg hK hA hR hΩ hnn hi hex htrace

end

assert_no_sorry MAKH.Frozen.uniform_on_compact
#print axioms MAKH.Frozen.uniform_on_compact
assert_no_sorry MAKH.Frozen.finite_modulus
#print axioms MAKH.Frozen.finite_modulus
assert_no_sorry MAKH.Frozen.jets_of_covariant
#print axioms MAKH.Frozen.jets_of_covariant
assert_no_sorry MAKH.Frozen.jets_of_dini
#print axioms MAKH.Frozen.jets_of_dini
assert_no_sorry MAKH.Frozen.estimates_of_trace
#print axioms MAKH.Frozen.estimates_of_trace
assert_no_sorry MAKH.Frozen.root_dini_of_smooth_trace
#print axioms MAKH.Frozen.root_dini_of_smooth_trace
