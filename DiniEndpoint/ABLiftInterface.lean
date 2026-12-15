module
public import DiniEndpoint.ABDiskContact
public import DiniEndpoint.ABDetLift
/-! Horizontal comparison in a unitary frame at a genuine contact. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u v w o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {x : M} {X z : TangentSpace 𝓘(ℝ,E) x} {m : ℝ} {hw : IsPositiveForm J ωg}
open OrbitCenter


def GraphBounds (n : ℕ) (hw : IsPositiveForm J ωg) (G H r R : ℝ) : Prop :=
  ∀ x : M, ∃ e : Frame (I:=I₀) x, SmoothFrame (I:=I₀) (x:=x) r e ∧
    ∀ z : TangentSpace I₀ x, ‖z‖ < r →
    (∃ P₀, TiltControl (E:=E) x e z P₀ R) ∧
    ∃ T₀ : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ‖T₀‖ ≤ R*‖z‖ ∧
    ∀ (p : ℕ) (o F u v w : M → ℝ) (f : ℝ → M → ℝ) (Ω : ℝ → ℝ)
      (T B K P κ A C D t μ β ρ L U Q : ℝ) (X : TangentSpace I₀ x),
    ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z →
    DiskParameters p κ A C B H D G L U Q → L^3*β ≤ 1 →
    let a := fun y => f t y + (v y-u y)/t
    let b := fun y => f (2*t) y + (w y-v y)/(2*t)
    ∀ P₀ : DiagonalGauge n J ωg v a x,
    b (riemannianExp I₀ M x z) - a x - mvfderiv I₀ a x z - R*K*‖z‖^2*P₀.mass ≤
      P₀.lift T₀ (fun h => endpoint (I:=I₀) (x:=x) w e h - base (I:=I₀) v x h.1 -
        covector (I:=I₀) (x:=x) v e h.1 h.2) z

end MAKH.AB.Auxiliary
