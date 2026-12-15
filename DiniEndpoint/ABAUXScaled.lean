module
public import DiniEndpoint.ABAUXGraph

/-!
# The smooth comparison on the rescaled approximation classes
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

open Mollify

theorem scaled_of_graph {χ : TwoField E M}
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A₀ : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t)
    (hgraph : ∀ G H : ℝ, 0 < G → 2 ≤ H → ∃ r R : ℝ, 0 < r ∧ 1 ≤ R ∧ GraphBounds n hw G H r R) :
    ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (R/S) 1 →
      SmoothComparison n hw hχ A₀ (R/S) (scaled S Ω) := by
  intro S hS hi
  have hp := zero_lt_one.trans_le hS
  have hinc (t : ℝ) (ht : t ∈ Icc 0 (R/S)) : S*t ∈ Icc 0 R :=
    ⟨mul_nonneg hp.le ht.1,by rw [mul_comm]; exact (le_div_iff₀ hp).mp ht.2⟩
  apply smooth_of_graph hd hn hJ hw hχ hg A₀ (div_pos hR hp) _ _ hi hgraph
  · intro a ha b hb hab
    exact mul_le_mul_of_nonneg_left (add_le_add (hm (hinc a ha) (hinc b hb)
      (mul_le_mul_of_nonneg_left hab hp.le)) hab) hp.le
  · intro a ha
    exact mul_nonneg hp.le (add_nonneg (hnn _ (hinc a ha)) ha.1)

end MAKH.AB.Auxiliary
