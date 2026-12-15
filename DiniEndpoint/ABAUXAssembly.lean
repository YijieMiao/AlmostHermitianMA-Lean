module
public import DiniEndpoint.ABAUXFinalChoices

/-!
# Dyadic comparison after fixing all constants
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

def DiskEstimates (n : ℕ) (hw : IsPositiveForm J ωg) : Prop :=
  ∀ (p : ℕ) (κ ε₀ A C B H D G R₀ C₀ B₀ δ : ℝ), 1 ≤ C →
    Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ →
    DiskInput n hw p κ A C B H D G C₀ δ

theorem local_bounds (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hΩ : CommonModulus Ω R) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hdisk : DiskEstimates n hw) : LocalBounds n hw Ω C B := by
  obtain ⟨p,κ,ε₀,A,H,D,G,R₀,C₀,B₀,δ,h⟩ := regime hd hn hJ hw hg hB C
  obtain ⟨hp,hk,hA,_,hc,hcost⟩ := h.bounds
  let c₁ := coercion κ C₀*ratio A C
  have hc₁ : 0 < c₁ := mul_pos hc (ratio_pos A C)
  obtain ⟨D₀,hD⟩ := exists_gt (max 0 ((initialBound p A C+3)/c₁))
  obtain ⟨hD₀,hl⟩ := max_lt_iff.mp hD
  have hlim : initialBound p A C+3 < c₁*D₀ := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc₁).mp hl
  obtain ⟨δ₀,hδ₀,hend⟩ := Auxiliary.endpoint hd hn hJ hg (h.path_decrease hd hn hJ hg)
    hp hk hA h.height h.init hc₁ hcost hB hΩ hD₀ h.positive
  obtain ⟨L,U,Q,Z,δ',hδ',hle,hpar,hchoice,hcontact⟩ := h.disk_choices hΩ hD₀ hδ₀
    (hdisk p κ ε₀ A C B H D G R₀ C₀ B₀ δ hC h)
  exact ⟨p,κ,A,D₀,c₁,diffCost p A C H B D G,δ',H,D,G,L,U,Q,G,phaseBound A C,Z,coercion κ C₀,
    hD₀,hc₁,hcost,hδ',hlim,by linarith only [h.init],hpar,hchoice,h.jet,hend.shrink hle,hcontact⟩

theorem comparison_of_disk {χ : TwoField E M}
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (A₀ : ℝ) (hR : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R 1)
    (hdisk : DiskEstimates n hw) :
    SmoothComparison n hw hχ A₀ R Ω :=
  smooth_comparison hd hn hJ hw hχ hg A₀ hR hm hnn hi
    (fun _ _ _ hΩ hC hB => local_bounds hd hn hJ hw hg hΩ hC hB hdisk)

end MAKH.AB.Auxiliary
