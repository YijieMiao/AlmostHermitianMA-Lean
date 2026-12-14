module
import MAKH
import Mathlib.Util.AssertNoSorry

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace
open MAKH MAKH.Accel MAKH.AH MeasureTheory MAKH.Profile MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "S₀" => MAKH.Paired.segment
set_option maxHeartbeats 2300000


open MAKH.OrbitCenter (base)
open MAKH.Paired (matVal)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
set_option synthInstance.maxSize 4096

variable [ConnectedSpace M]
open MAKH.TwoPoint
open MAKH.Intrinsic

example (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T :=
  MAKH.Profile.uniform_smooth_estimate_exact hdim hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F

assert_no_sorry MAKH.Profile.uniform_smooth_estimate_exact
#print axioms MAKH.Profile.uniform_smooth_estimate_exact

example (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (R K_F : ℝ) (Ω : ℝ → ℝ) (hD : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      ∃! τ, TraceDensity n hw hχ φ τ ∧
        |b| + (⨆ x, |φ x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖) +
          hessianSup (E:=E) φ + (⨆ x, τ x) ≤ C :=
  MAKH.Profile.smooth_dini_bound hdim hn hj hw hχ hg R K_F Ω hD

assert_no_sorry MAKH.Profile.smooth_dini_bound
#print axioms MAKH.Profile.smooth_dini_bound
