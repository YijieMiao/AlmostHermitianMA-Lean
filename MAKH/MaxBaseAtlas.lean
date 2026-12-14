module
public import MAKH.MaxBaseFiber
public import MAKH.MaxBaseFrame

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile

variable {M V F : Type*} [MetricSpace M] [TopologicalSpace V] [TopologicalSpace F]

/-- On a compact atlas, the choice of chart is locally constant.
Duplicating overlap points avoids assuming a parallelization. -/
theorem atlas_continuous {s : Finset M} {r : M → ℝ}
    {f : M → M → V → F}
    (hf : ∀ i y, y ∈ closedBall i (r i) → ∀ v,
      ContinuousAt (Function.uncurry (f i)) (y,v)) :
    let S := ⋃ i ∈ (s : Set M), ({i} : Set M) ×ˢ closedBall i (r i)
    Continuous (fun z : S × V => f z.1.1.1 z.1.1.2 z.2) := by
  intro S
  have hm (w : S) : w.val.1 ∈ s ∧ w.val.2 ∈ closedBall w.val.1 (r w.val.1) := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp w.property
    have he : w.val.1 = i := h.1
    rw [he]
    exact ⟨hi,h.2⟩
  rw [continuous_iff_continuousAt]
  intro z
  have ht : Continuous (fun p : S × V => (p.1.1.2,p.2)) := by fun_prop
  have hi : Continuous (fun p : S × V => p.1.1.1) := by fun_prop
  let i := z.1.1.1
  have hop : IsOpen ((s : Set M) \ {i})ᶜ := (show ((s : Set M) \ {i}).Finite from s.finite_toSet.sdiff).isClosed.isOpen_compl
  have hn : i ∈ ((s : Set M) \ {i})ᶜ := by simp
  refine ((hf i _ (hm z.1).2 z.2).comp (f:=fun p : S × V => (p.1.1.2,p.2)) ht.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [hi.continuousAt.preimage_mem_nhds (hop.mem_nhds hn)] with p hp
  have he : p.1.1.1 = i := by
    by_contra h
    exact hp ⟨(hm p.1).1,h⟩
  exact congrArg (fun j => f j p.1.1.2 p.2) he

section Manifold
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]


set_option maxHeartbeats 1800000 in
/-- A compact family of orthonormal frames covering the whole manifold.
Joint regularity of the exponential pullbacks includes both fibre derivatives. -/
theorem compact_frame_coordinates {φ W : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) :
    ∃ S : Set (M × M), IsCompact S ∧ Function.Surjective (fun z : S => z.1.2) ∧
    ∃ e : ∀ z : S, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I z.1.2,
      let U := fun z : S => tangentPotential I φ W z.1.2 ∘ e z
      (∀ z, ContDiff ℝ ∞ (U z)) ∧ (∀ z, U z 0 = 0) ∧
      Continuous (Function.uncurry U) ∧
      Continuous (fun p : S × FrameSpace E => fderiv ℝ (U p.1) p.2) ∧
      Continuous (fun p : S × FrameSpace E => Jet.d2 (U p.1) p.2) := by
  choose A ho hx f hf using smooth_local_potential hφ hW hw
  have hb (x : M) : ∃ r > 0, closedBall x r ⊆ A x :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((ho x).mem_nhds (hx x))
  choose r hr hr' using hb
  have hcov : univ ⊆ ⋃ i, ball i (r i) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  let S := ⋃ i ∈ (s : Set M), ({i} : Set M) ×ˢ closedBall i (r i)
  have hS : IsCompact S := s.finite_toSet.isCompact_biUnion fun i _ =>
    isCompact_singleton.prod (isCompact_closedBall i (r i))
  have hsur : Function.Surjective (fun z : S => z.1.2) := by
    intro y
    obtain ⟨x,hx',hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨⟨(x,y),mem_iUnion₂.mpr ⟨x,hx',rfl,ball_subset_closedBall hy⟩⟩,rfl⟩
  have hm (w : S) : w.val.2 ∈ A w.val.1 := by
    obtain ⟨i,_,h⟩ := mem_iUnion₂.mp w.property
    have he : w.val.1 = i := h.1
    rw [he]
    exact hr' _ h.2
  choose e he using fun z : S => (hf _ _ (hm z)).1
  refine ⟨S,hS,hsur,e,?_⟩
  have he' : (fun z : S => tangentPotential I φ W z.1.2 ∘ e z) =
      (fun z => f z.1.1 z.1.2) := funext fun z => (he z).symm
  intro U
  change U = _ at he'
  rw [he']
  refine ⟨fun z => smooth_on_fiber (I:=I) (f:=f z.1.1) (hf _ _ (hm z)).2,?_,?_,?_,?_⟩
  · intro z
    dsimp only
    rw [he z]
    simp [tangentPotential,riemannianExp_zero]
  · exact atlas_continuous (s:=s) (r:=r) (f:=f) fun i y hy v =>
      ((hf i y (hr' i hy)).2 v).continuousAt
  · exact atlas_continuous (s:=s) (r:=r) (f:=fun i y => fderiv ℝ (f i y))
      fun i y hy v => (smooth_fiber_derivative ((hf i y (hr' i hy)).2 v)).continuousAt
  · exact atlas_continuous (s:=s) (r:=r) (f:=fun i y => Jet.d2 (f i y))
      fun i y hy v => (smooth_fiber_derivative
        (smooth_fiber_derivative ((hf i y (hr' i hy)).2 v))).continuousAt

end Manifold
end MAKH.Profile
