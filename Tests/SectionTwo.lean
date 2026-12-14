module

import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000


open MAKH.TwoPoint MAKH.CTW SobolevH1

variable [ConnectedSpace M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ G : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ G ∧
      (∀ p, realWedge (atCenter χ p) (center_skew hχ p) ^ n =
        Real.exp (G p) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
      ∀ {φ F : M → ℝ} {b : ℝ}, solution n hw hχ φ F b →
      ∃ f : M → ℝ, (∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
        (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
        f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) ∧
        (∀ p, 0 < f p ∧ f p = Real.exp (F p+b) * Real.exp (G p) ∧
          Real.log (f p) = F p+b+G p) ∧
        (∀ g : M → ℝ, (∀ p, realWedge (potentialForm φ (inFrame J) (atCenter ωg) p)
          (potentialForm_skew φ _ _ p (center_skew hw p)) ^ n =
          g p • realWedge (atCenter ωg p) (center_skew hw p) ^ n) → g = f) :=
  solution_density hd hj hw hχ

example (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂dV :=
  estimate_2_3_riemannian hd hJ hw hχ K

example (hd : finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂volumeLaw (E:=E) n :=
  estimate_2_3_normalized hd hj hw hχ K

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) {φ f : M → ℝ} (hf : Canonical n hw φ f) :
    TraceDensity n hw hw φ (fun x => (n:ℝ) + f x) :=
  trace_identity hd hj hw hf

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {χ : TwoField E M} {hχ : IsPositiveForm J χ}
      {φ F : M → ℝ} {b : ℝ}, solution n hw hχ φ F b → ∀ x,
      -laplaceBeltrami I₀ φ x ≤ 2*(n:ℝ) + L*‖mgradient I₀ φ x‖ :=
  laplace_lower hd hj hw hg

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) →
      (∫ x, φ x ^ 2 ∂dV) + (∫ x, ‖mgradient I₀ φ x‖^2 ∂dV) ≤ C :=
  energy_bound hd hj hw hχ hg K

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : C^∞⟮I₀,M; ℝ⟯) (F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → (∀ x, |F x| ≤ K) → ‖ofSmooth φ‖ ≤ C :=
  h1_bound hd hj hw hχ hg K

example (u : ℕ → SobolevH1 I₀ M) {B : ℝ} (hb : ∀ i, ‖u i‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (fun i => lowerExponent (toLp (u (σ i)))) :=
  rellich_h1 u hb

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (K : ℝ) (u : ℕ → C^∞⟮I₀,M; ℝ⟯) (F : ℕ → M → ℝ) (b : ℕ → ℝ)
    (hu : ∀ i, solution n hw hχ (u i) (F i) (b i)) (hF : ∀ i x, |F i x| ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      CauchySeq (fun i => ContinuousMap.toLp 1 dV ℝ (u (σ i) : C(M,ℝ))) ∧
      CauchySeq (fun i => (u (σ i) : C(M,ℝ))) :=
  solution_subsequence hd hj hw hχ hg K u F b hu hF

example (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ θ : ℝ → ℝ, (∀ r, 0 ≤ θ r) ∧ Monotone θ ∧ θ 0 = 0 ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (φ : C^∞⟮I₀,M; ℝ⟯) (F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
        (∀ y, |F y| ≤ K) → ∀ x y, |φ x - φ y| ≤ θ (dist x y) :=
  modulus_via_h1 hd hj hw hχ hg K

end MAKH.Abp

assert_no_sorry MAKH.Abp.volume_positive
#print axioms MAKH.Abp.volume_positive
assert_no_sorry MAKH.Abp.estimate_2_3_riemannian
#print axioms MAKH.Abp.estimate_2_3_riemannian
assert_no_sorry MAKH.Abp.background_density
#print axioms MAKH.Abp.background_density
assert_no_sorry MAKH.Abp.topVolume
#print axioms MAKH.Abp.topVolume
assert_no_sorry MAKH.Abp.totalVolume
#print axioms MAKH.Abp.totalVolume
assert_no_sorry MAKH.Abp.volumeLaw
#print axioms MAKH.Abp.volumeLaw
assert_no_sorry MAKH.Abp.topVolume_finite
#print axioms MAKH.Abp.topVolume_finite
assert_no_sorry MAKH.Abp.totalVolume_eq
#print axioms MAKH.Abp.totalVolume_eq
assert_no_sorry MAKH.Abp.totalVolume_pos
#print axioms MAKH.Abp.totalVolume_pos
assert_no_sorry MAKH.Abp.volumeLaw_probability
#print axioms MAKH.Abp.volumeLaw_probability
assert_no_sorry MAKH.Abp.volumeLaw_integral
#print axioms MAKH.Abp.volumeLaw_integral
assert_no_sorry MAKH.Abp.topVolume_chart
#print axioms MAKH.Abp.topVolume_chart
assert_no_sorry MAKH.Abp.trace_identity
#print axioms MAKH.Abp.trace_identity
assert_no_sorry MAKH.Abp.trace_lower
#print axioms MAKH.Abp.trace_lower
assert_no_sorry MAKH.Abp.laplace_lower
#print axioms MAKH.Abp.laplace_lower
assert_no_sorry MAKH.Abp.global_energy
#print axioms MAKH.Abp.global_energy
assert_no_sorry MAKH.Abp.energy_bound
#print axioms MAKH.Abp.energy_bound
assert_no_sorry MAKH.Abp.h1_bound
#print axioms MAKH.Abp.h1_bound
assert_no_sorry MAKH.Abp.lowerExponent
#print axioms MAKH.Abp.lowerExponent
assert_no_sorry MAKH.Abp.lowerExponent_ae
#print axioms MAKH.Abp.lowerExponent_ae
assert_no_sorry MAKH.Abp.lowerExponent_dist
#print axioms MAKH.Abp.lowerExponent_dist
assert_no_sorry MAKH.Abp.rellich_h1
#print axioms MAKH.Abp.rellich_h1
assert_no_sorry MAKH.Abp.rellich_smooth
#print axioms MAKH.Abp.rellich_smooth
assert_no_sorry MAKH.Abp.solution_subsequence
#print axioms MAKH.Abp.solution_subsequence
assert_no_sorry MAKH.Abp.modulus_via_h1
#print axioms MAKH.Abp.modulus_via_h1
assert_no_sorry MAKH.Abp.solution_density
#print axioms MAKH.Abp.solution_density
assert_no_sorry MAKH.Abp.volumeLaw_rescale
#print axioms MAKH.Abp.volumeLaw_rescale
assert_no_sorry MAKH.Abp.estimate_2_3_normalized
#print axioms MAKH.Abp.estimate_2_3_normalized
