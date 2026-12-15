module

public import DiniEndpoint.ABGaugeBounds
public import DiniEndpoint.ABFrameBounds

/-! Local derivatives of a unitary gauge on compact subsets. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
open Metric Manifold TauCeti.Manifold MAKH.Riemannian
open MAKH.Frozen MAKH.ABSharp MAKH.Strong MAKH.Chart MAKH.Intrinsic MAKH.CTW MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

variable [CompactSpace M] [ConnectedSpace M]
local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}


theorem uniform_local_gauge (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (X : Fin n → Fld)
    (ho : IsOpen U) {K : Set M} (hk : IsCompact K) (hku : K ⊆ U)
    (hs : ∀ i, SmoothOnField E U (X i))
    (hn : ∀ p ∈ U, entries (J p) (ωg p) (fun i => X i p) = 1) :
    ∃ C ≥ (1:ℝ), ∀ u F : M → ℝ, Auxiliary.LogVolume n hw u F → ∀ x ∈ K,
      ∃ Q : DiagonalGauge n J ωg u F x, Q.bound C := by
  obtain ⟨C,hC,h⟩ := rotations_on_subsets ho hk hku (expanded_smooth hJ ho X hs)
  refine ⟨C,hC,?_⟩
  intro v G hv y hy
  obtain ⟨Q,A,hA⟩ := rotate_at hd hJ hv y X ho (hku hy) hs hn
  obtain ⟨T,hT,ht,hy'⟩ := _root_.mem_nhds_iff.mp (hA.and (ho.mem_nhds (hku hy)))
  have ht' : T ⊆ U := fun _ hp => (hT hp).2
  have he := expanded_rotate hJ (U:=T) Q.X X A (fun _ hp => (hT hp).1)
  exact ⟨Q,fun i j k => h T ht' ht _ _ _ (he i) (he j) (he k) y ⟨hy,hy'⟩⟩

theorem gauge_neighborhood (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    {v G : M → ℝ} (hv : Auxiliary.LogVolume n hw v G) (y : M) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ u F : M → ℝ, Auxiliary.LogVolume n hw u F → ∀ x ∈ ball y r,
        ∃ Q : DiagonalGauge n J ωg u F x, Q.bound C := by
  obtain ⟨P⟩ := diagonal_gauge hd hJ hv y
  obtain ⟨S,hS,ho,hy⟩ := _root_.mem_nhds_iff.mp (P.intrinsic_norm.and
    (eventually_all.mpr P.X_smooth))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
  obtain ⟨C,hC,h⟩ := uniform_local_gauge hd hJ hw P.X ho (isCompact_closedBall _ _) hs
    (fun i _ hp => ((hS hp).2 i).contMDiffWithinAt) (fun _ hp => (hS hp).1)
  exact ⟨r,C,hr,hC,fun u F hu x hx => h u F hu x (ball_subset_closedBall hx)⟩

/-- The finite set of background frames and the derivative constant
are chosen before the potential or the point of diagonalization. -/
theorem uniform_gauge (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) :
    ∃ C ≥ (1:ℝ), ∀ u F : M → ℝ, Auxiliary.LogVolume n hw u F → ∀ x : M,
      ∃ Q : DiagonalGauge n J ωg u F x, Q.bound C := by
  by_cases he : ∃ v G : M → ℝ, Auxiliary.LogVolume n hw v G
  · obtain ⟨v,G,hv⟩ := he
    choose r C hr _ hc using gauge_neighborhood hd hJ hv
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
      (fun y => ball y (r y)) (fun _ => isOpen_ball)
      (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (hr y)⟩)
    obtain ⟨B,hB⟩ := (s.finite_toSet.image C).bddAbove
    refine ⟨max 1 B,le_max_left _ _,?_⟩
    intro u F hu x
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have hle : C y ≤ max 1 B :=
      (hB (mem_image_of_mem C hy)).trans (le_max_right _ _)
    obtain ⟨Q,hQ⟩ := hc y u F hu x hx
    refine ⟨Q,?_⟩
    intro i j k
    obtain ⟨a,b,c,d⟩ := hQ i j k
    exact ⟨a.trans hle,b.trans hle,c.trans hle,d.trans hle⟩
  exact ⟨1,le_rfl,fun u F hu => (he ⟨u,F,hu⟩).elim⟩

end MAKH.AB
