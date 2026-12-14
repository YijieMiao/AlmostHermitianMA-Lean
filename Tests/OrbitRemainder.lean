module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
open MAKH MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint


example (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ D δ k : ℝ, 0 ≤ D → 0 < δ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (k < K → K/2 < m → m ≤ C*K → IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m →
        ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
        (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
        0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
        let r := √(cost intervalLaw id B u)
        let U := fun v => φ (riemannianExp I₀ M x v)
        let L := ((∫ t, U (u t) ∂intervalLaw) - U 0) / r^2
        r < δ → ∀ g : ℝ → TangentSpace I₀ x, g =ᵐ[intervalLaw] u →
        (∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
          ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)) →
        ∃ ℓ : TangentSpace I₀ x, ∀ᵐ z ∂intervalLaw,
          U (g z) - U 0 - inner ℝ ℓ (g z) - (2-θ r)*L/2 * ‖g z‖^2 ≤
            D * (L*r^2) * √(Ω r+r)) →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T :=
  bound_of_radial_remainder hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A

assert_no_sorry MAKH.Profile.bound_of_radial_remainder
#print axioms MAKH.Profile.bound_of_radial_remainder
