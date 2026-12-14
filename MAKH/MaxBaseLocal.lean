module
public import MAKH.MaxBaseRiemannian
public import MAKH.GeoPathSegment

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

set_option maxHeartbeats 1600000 in
theorem normal_frame_maps {r : ℝ} (hn : ∀ y : M, IsNormalDomain I M y (ball 0 r)) (x : M) :
    ∃ (S : Set M) (f : M → FrameSpace E → M) (g : M → M → FrameSpace E),
    IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S,
      (∃ e : FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y,
        f y = riemannianExp I M y ∘ e ∧ g y = e.symm ∘ riemannianLog I M y (ball 0 r)) ∧
      (∀ v, ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I ∞ (Function.uncurry f) (y,v)) ∧
      ∀ z, dist y z < r → ContMDiffAt (I.prod I) 𝓘(ℝ,FrameSpace E) ∞
        (Function.uncurry g) (y,z) := by
  let e := trivializationAt E (TangentSpace I : M → _) x
  let c := Module.finBasis ℝ E
  let u (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y,hy⟩ i else 0
  let w (z : M × FrameSpace E) : TangentSpace I z.1 := ∑ i, z.2 i • u i z.1
  let F (z : M × FrameSpace E) : TangentBundle I M := ⟨z.1,w z⟩

  let G (y z : M) : FrameSpace E := WithLp.toLp 2 (fun i =>
    ⟪u i y, riemannianLog I M y (ball 0 r) z⟫_ℝ)
  refine ⟨e.baseSet,fun y v => riemannianExp I M y (w (y,v)),G,
    e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt' x,?_⟩
  intro y hy
  refine ⟨?_,?_,?_⟩
  · refine ⟨(e.orthonormalBasis c ⟨y,hy⟩).repr.symm,?_,?_⟩
    · funext v
      simp only [Function.comp_apply,← OrthonormalBasis.sum_repr_symm,w,u,dite_eq_left hy]
    · funext z
      ext i
      simp [G,OrthonormalBasis.repr_apply_apply,u,hy]
  · intro v
    have hf : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I ∞ Prod.fst (y,v) := contMDiffAt_fst
    have hF : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I.tangent ∞ F (y,v) := by
      refine ContMDiffAt.sum_sectionAlong (V:=TangentSpace I) Finset.univ
        (fun i (z : M × FrameSpace E) => z.2 i • u i z.1) hf ?_
      intro i _
      have hu : ContMDiffAt I I.tangent ∞ (fun z : M =>
          (⟨z,u i z⟩ : TangentBundle I M)) y :=
        (e.contMDiffOn_orthonormalBasis (I:=I) (n:=∞) c i).contMDiffAt (e.open_baseSet.mem_nhds hy)
      have ha : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) 𝓘(ℝ) ∞
          (fun z : M × FrameSpace E => z.2 i) (y,v) :=
        ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.contDiffAt.contMDiffAt).comp (y,v) contMDiffAt_snd
      exact ha.smul_totalSpace (hu.comp (y,v) hf)
    have hexp : ContMDiffAt I.tangent I ∞ (fun z : TangentBundle I M =>
        riemannianExp I M z.1 z.2) (F (y,v)) := by
      apply contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      apply isOpen_setOfPred_mem_expDomain.mem_nhds
      change w (y,v) ∈ expDomain I M y
      rw [expDomain_eq_univ_of_completeSpace]
      exact mem_univ _
  
    exact hexp.comp (y,v) hF
  · intro z hz
    let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    let a (p : M × M) (i : Fin (Module.finrank ℝ E)) :=
      ⟪u i p.1,riemannianLog I M p.1 (ball 0 r) p.2⟫_ℝ
    have ha : ContMDiffAt (I.prod I) 𝓘(ℝ,Fin (Module.finrank ℝ E) → ℝ) ∞ a (y,z) := by
      apply contMDiffAt_pi_module_iff.mpr
      intro i
      have hu : ContMDiffAt I I.tangent ∞ (fun q : M =>
          (⟨q,u i q⟩ : TangentBundle I M)) y :=
        (e.contMDiffOn_orthonormalBasis (I:=I) (n:=∞) c i).contMDiffAt (e.open_baseSet.mem_nhds hy)
      have hu' : ContMDiffAt (I.prod I) I.tangent ∞
          (fun p : M × M => (⟨p.1,u i p.1⟩ : TangentBundle I M)) (y,z) :=
        hu.comp (y,z) contMDiffAt_fst
      exact ContMDiffAt.inner_bundle (F:=E) (E:=TangentSpace I) (b:=Prod.fst)
        (v:=fun p : M × M => u i p.1) (w:=fun p : M × M => riemannianLog I M p.1 (ball 0 r) p.2)
        hu' (GeoPath.lift_smooth hn hz)
    exact P.contDiff.contDiffAt.contMDiffAt.comp (y,z) ha

end MAKH.Profile
