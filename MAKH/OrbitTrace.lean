module

public import MAKH.OrbitSmooth
public import MAKH.AccelExact
public import MAKH.OrbitAbsorptionScale
public import MAKH.OrbitTransportHessian
public import MAKH.AccelPair


@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint

open MAKH.OrbitCenter CovariantDerivative

open Mollify
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 4096


/-- Trace bound in the exact form used along the smooth continuity
path and for the regularizations of the prescribed density. -/
theorem uniform_trace (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) :
    ∀ (A R : ℝ) (Ω : ℝ → ℝ), 0 ≤ A → 0 < R → MonotoneOn Ω (Icc 0 R) →
      (∀ t ∈ Icc 0 R, 0 ≤ Ω t) → DiniAt Ω R (1/2) →
      ∃ T : ℝ, ∀ (u G : M → ℝ) (b : ℝ) (τ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ G →
        (∀ x, |G x| ≤ A) → IsDataModulus G Ω R →
        ContMDiff I₀ 𝓘(ℝ) ∞ u → solution n hw hχ u G b →
        TraceDensity n hw hχ u τ → (⨆ x, τ x) ≤ T := by
  intro A R Ω _ hR hm hΩ hD
  by_cases h : ∃ G : M → ℝ, IsDataModulus G Ω R
  · obtain ⟨_,_,hR',_,_,_,ht,_⟩ := h
    obtain ⟨T,_,hT⟩ := uniform_smooth_estimate_exact hd hn hj hw hχ hg hR hR'
      (hm.mono Ioc_subset_Icc_self) (fun t h => hΩ t (Ioc_subset_Icc_self h)) ht hD A
    refine ⟨T,?_⟩
    intro u G b τ _ hF hm' hu hsol hτ
    obtain ⟨τ',hτ',ht'⟩ := (hT u G b hsol hu hF hm').2
    rwa [(trace_exists hd hj hw hχ u).unique hτ hτ']
  · exact ⟨0,fun _ G _ _ _ _ hG => (h ⟨G,hG⟩).elim⟩

end MAKH.Profile
