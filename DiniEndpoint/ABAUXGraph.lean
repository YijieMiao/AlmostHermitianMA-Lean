module
public import DiniEndpoint.ABAUXAssembly
public import DiniEndpoint.ABLLHorizontal
/-!
# The smooth Hessian comparison from horizontal geometry
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace 𝓘(ℝ,E) x}
open OrbitCenter Largest
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

theorem disk_estimates (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hgraph : ∀ G H : ℝ, 0 < G → 2 ≤ H → ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ GraphBounds n hw G H r R) :
    DiskEstimates n hw := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  intro p κ ε₀ A C B H D G R₀ C₀ B₀ δ _ hrg
  obtain ⟨r,R,hr,hR,hg'⟩ := hgraph G H hrg.hessian hrg.height
  refine ⟨r,R,horizontalSize n A C H B D G R R₀ C₀,hr,hR,?_⟩
  intro o F u v w f Ω T K P t μ β ρ L U Q Z x X z h hpar hδ hβ ht hsmall hU hZ hm hf' hQ hZ' hc
  exact h.contact_of_graph hd hJ hg hpar hrg hδ hg' hr hR hβ ht hsmall hU hZ hm hf'
    le_rfl le_rfl hQ hZ' hc

theorem smooth_of_graph {χ : TwoField E M}
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A₀ : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hgraph : ∀ G H : ℝ, 0 < G → 2 ≤ H → ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ GraphBounds n hw G H r R) :
    SmoothComparison n hw hχ A₀ R Ω :=
  comparison_of_disk hd hn hJ hw hχ hg A₀ hR hm hnn hi
    (disk_estimates hd hn hJ hw hg hgraph)

end MAKH.AB.Auxiliary
