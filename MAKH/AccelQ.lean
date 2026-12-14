module
public import MAKH.AccelCancel
public import MAKH.AccelEndpoint
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

open MeasureTheory MAKH.Profile MAKH.Paired
open MAKH.OrbitCenter (Frame SmoothFrame)
local notation "S₀" => MAKH.Paired.segment
variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
variable {δ ρ B m p q r L : ℝ} {ψ : ℝ → ℝ}

/-- The quadratic form computed in an arbitrary smooth isometric frame
equals the genuine radial second variation, including acceleration. -/
theorem radial_Q (x : M) {F : Frame (I:=I₀) x}
    (hf : SmoothFrame δ F) (hδ : 0 < δ) {X : TangentSpace I₀ x}
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {w : TangentSpace I₀ x → ℝ} {h H : ℝ → TangentSpace I₀ x}
    (hd : Data m ρ B r p q L (OrbitCenter.base (I:=I₀) φ x) w
      (OrbitCenter.endpoint φ F) ψ h)
    (hmax : Maximizes m ρ B (OrbitCenter.base (I:=I₀) φ x) w (OrbitCenter.endpoint φ F) ψ h)
    (hH : ContinuousOn H S₀) (hH₀ : (∫ z,H z ∂intervalLaw) = 0) :
    let u := OrbitCenter.base (I:=I₀) φ x
    let U := OrbitCenter.endpoint φ F
    let A := deriv (gauge x F X P) 0
    let Y := fun z => H z + A (h z)
    let R := fun z => deriv (deriv (φ ∘ endpoint x X P (h z) (H z))) 0
    ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧ ContinuousOn R S₀ ∧
    0 ≤ Q B r p q L u w U h X Y ∧
    Q B r p q L u w U h X Y =
      L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B r p q (fderiv ℝ w 0 X) h H) +
      fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z,R z ∂intervalLaw := by
  intro u U A Y R
  let D := deriv (deriv (gauge x F X P)) 0
  let J := fun z => extra A D (h z) (H z)
  have he : R = fun z => endpointB U h X Y z + fderiv ℝ U (0,h z) (0,J z) :=
    funext fun z => (endpoint_second x hf hδ hp hφ (h z) (H z)).deriv
  rw [he]
  exact transfer_quadratic hd hmax hH hH₀ (gauge_smooth x hf hδ hp)
    (gauge_zero x hf.1 hp) (gauge_norm x F hp) X

end MAKH.Accel
