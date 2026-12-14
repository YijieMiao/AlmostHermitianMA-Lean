module

public import MAKH.OrbitCenterFrame

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- Jointly smooth isometric identifications on a neighborhood. We use
Gram–Schmidt on a local trivialization, and make no assertion of
continuity for the auxiliary values outside this neighborhood. -/
theorem local_isometry (p : M) :
    ∃ S : Set M, IsOpen S ∧ p ∈ S ∧
      ∃ e : ∀ y : M, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y,
      ∀ y ∈ S, ∀ v, ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I.tangent ∞
        (fun z : M × FrameSpace E => (⟨z.1,e z.1 z.2⟩ : TangentBundle I M)) (y,v) := by
  let t := trivializationAt E (TangentSpace I : M → _) p
  let c := Module.finBasis ℝ E
  let u (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ t.baseSet then t.orthonormalBasis c ⟨y,hy⟩ i else 0
  let w (z : M × FrameSpace E) : TangentSpace I z.1 := ∑ i, z.2 i • u i z.1
  let e (y : M) : FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y :=
    if hy : y ∈ t.baseSet then (t.orthonormalBasis c ⟨y,hy⟩).repr.symm
    else ((trivializationAt E (TangentSpace I : M → _) y).orthonormalBasis c
      ⟨y,FiberBundle.mem_baseSet_trivializationAt' y⟩).repr.symm
  refine ⟨t.baseSet,t.open_baseSet,FiberBundle.mem_baseSet_trivializationAt' p,e,?_⟩
  intro y hy v
  have hf : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I ∞ Prod.fst (y,v) := contMDiffAt_fst
  have hF : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I.tangent ∞
      (fun z : M × FrameSpace E => (⟨z.1,w z⟩ : TangentBundle I M)) (y,v) := by
    refine ContMDiffAt.sum_sectionAlong (V:=TangentSpace I) Finset.univ
      (fun i (z : M × FrameSpace E) => z.2 i • u i z.1) hf ?_
    intro i _
    have hu : ContMDiffAt I I.tangent ∞ (fun z : M =>
        (⟨z,u i z⟩ : TangentBundle I M)) y :=
      (t.contMDiffOn_orthonormalBasis (I:=I) (n:=∞) c i).contMDiffAt (t.open_baseSet.mem_nhds hy)
    have ha : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) 𝓘(ℝ) ∞
        (fun z : M × FrameSpace E => z.2 i) (y,v) :=
      ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.contDiffAt.contMDiffAt).comp (y,v) contMDiffAt_snd
    exact ha.smul_totalSpace (hu.comp (y,v) hf)
  apply hF.congr_of_eventuallyEq
  have hn : ∀ᶠ z : M × FrameSpace E in 𝓝 (y,v), z.1 ∈ t.baseSet :=
    continuousAt_fst.preimage_mem_nhds (t.open_baseSet.mem_nhds hy)
  filter_upwards [hn] with z hz
  simp only [e,← OrthonormalBasis.sum_repr_symm,w,u,dite_eq_left hz]

variable [IsRiemannianManifold I M] [CompactSpace M]

/-- A radius valid for all centres. The base point is moved by the
actual exponential. Each fibre motion fixes the origin, is linear
isometric, and agrees with the identity at the selected centre. -/
theorem uniform_frames :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : M, ∃ F : Frame (I:=I) x, SmoothFrame δ F := by
  choose S ho hp e he using local_isometry (I:=I) (M:=M)
  have hcover : univ ⊆ ⋃ p, S p := fun p _ => mem_iUnion.mpr ⟨p,hp p⟩
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hcover
  refine ⟨δ,hδ,?_⟩
  intro x
  obtain ⟨p,hp'⟩ := hc x (mem_univ _)
  let F : Frame (I:=I) x := fun X => (e p x).symm.trans (e p (riemannianExp I M x X))
  refine ⟨F,?_,?_⟩
  · intro v
    have hh := congrArg (fun y => (⟨y,e p y ((e p x).symm v)⟩ : TangentBundle I M))
      (riemannianExp_zero (I:=I) x)
    simp only [LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh
  intro X hX v
  have hy : riemannianExp I M x X ∈ S p := hp' (by
    rw [mem_ball,dist_comm]
    exact (dist_riemannianExp_le (I:=I) x X).trans_lt hX)
  have hf : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) I ∞
      (fun z => riemannianExp I M x z.1) (X,v) :=
    (exp_smooth x X).comp (X,v) contDiffAt_fst.contMDiffAt
  have hg : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) 𝓘(ℝ,FrameSpace E) ∞
      (fun z => (e p x).symm z.2) (X,v) :=
    ((e p x).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      (X,v) contDiffAt_snd).contMDiffAt
  exact (he p _ hy ((e p x).symm v)).comp (X,v) (hf.prodMk hg)

end MAKH.OrbitCenter
