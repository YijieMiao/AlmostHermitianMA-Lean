module

public import MAKH.OrbitCenterUniform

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

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable [IsRiemannianManifold I M] [CompactSpace M] {R : ℝ}

abbrev AtlasFrame (I : ModelWithCorners ℝ E H) (M : Type*) [MetricSpace M]
    [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :=
  ∀ y : M, FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y

def AtlasSmooth (e : AtlasFrame I M) (S : Set M) :=
  ∀ y ∈ S, ∀ v, ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I.tangent ∞
    (fun z : M × FrameSpace E => (⟨z.1,e z.1 z.2⟩ : TangentBundle I M)) (y,v)

def out (e : AtlasFrame I M) (y : M) (v : FrameSpace E) := riemannianExp I M y (e y v)

def back (e : AtlasFrame I M) (R : ℝ) (y z : M) :=
  (e y).symm (riemannianLog I M y (ball 0 R) z)

def doubleExp (e : AtlasFrame I M) (y : M) (a : FrameSpace E × FrameSpace E) :=
  out e (out e y a.1) a.2

def transition (e : AtlasFrame I M) (R : ℝ) (y : M) (a : FrameSpace E × FrameSpace E) :=
  back e R y (doubleExp e y a)

variable {e : AtlasFrame I M} {S : Set M}

theorem out_smooth (hs : AtlasSmooth e S) {y : M} (hy : y ∈ S) (v : FrameSpace E) :
    ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) I ∞ (Function.uncurry (out e)) (y,v) := by
  have he : ContMDiffAt I.tangent I ∞
      (fun z : TangentBundle I M => riemannianExp I M z.1 z.2) (⟨y,e y v⟩ : TangentBundle I M) := by
    apply contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    apply isOpen_setOfPred_mem_expDomain.mem_nhds
    change e y v ∈ expDomain I M y
    rw [expDomain_eq_univ_of_completeSpace]
    exact mem_univ _
  exact he.comp (y,v) (hs y hy v)

omit [CompactSpace M] in
theorem back_smooth (hs : AtlasSmooth e S)
    (hn : ∀ x : M, IsNormalDomain I M x (ball 0 R))
    {y z : M} (hy : y ∈ S) (hz : dist y z < R) :
    ContMDiffAt (I.prod I) 𝓘(ℝ,FrameSpace E) ∞ (Function.uncurry (back e R)) (y,z) := by
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  let f (a : M × M) (i : Fin (Module.finrank ℝ E)) :=
    ⟪riemannianLog I M a.1 (ball 0 R) a.2, e a.1 (b i)⟫_ℝ
  have hf : ContMDiffAt (I.prod I) 𝓘(ℝ,Fin (Module.finrank ℝ E) → ℝ) ∞ f (y,z) := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hu : ContMDiffAt (I.prod I) I.tangent ∞ (fun a : M × M =>
        (⟨a.1,e a.1 (b i)⟩ : TangentBundle I M)) (y,z) :=
      (hs y hy (b i)).comp (y,z) (contMDiffAt_fst.prodMk contMDiffAt_const)
    exact ContMDiffAt.inner_bundle (F:=E) (E:=TangentSpace I) (b:=Prod.fst)
      (v:=fun a : M × M => riemannianLog I M a.1 (ball 0 R) a.2)
      (w:=fun a : M × M => e a.1 (b i)) (GeoPath.lift_smooth hn hz) hu
  have heq : Function.uncurry (back e R) = P ∘ f := by
    funext a
    ext i
    change (e a.1).symm (riemannianLog I M a.1 (ball 0 R) a.2) i = f a i
    rw [← EuclideanSpace.inner_basisFun_real,← (e a.1).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  rw [heq]
  exact P.contDiff.contDiffAt.contMDiffAt.comp (y,z) hf

theorem transition_smooth (hs : AtlasSmooth e S)
    (hn : ∀ x : M, IsNormalDomain I M x (ball 0 R))
    {y : M} {a : FrameSpace E × FrameSpace E} (hy : y ∈ S)
    (hx : out e y a.1 ∈ S) (hz : dist y (doubleExp e y a) < R) :
    ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) 𝓘(ℝ,FrameSpace E) ∞
      (Function.uncurry (transition e R)) (y,a) := by
  have h₁ : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) I ∞
      (fun p : M × (FrameSpace E × FrameSpace E) => out e p.1 p.2.1) (y,a) :=
    (out_smooth hs hy a.1).comp (y,a) (contMDiffAt_fst.prodMk
      (contDiffAt_fst.contMDiffAt.comp (y,a) contMDiffAt_snd))
  have h₂ : ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E × FrameSpace E)) I ∞
      (Function.uncurry (doubleExp e)) (y,a) :=
    (out_smooth hs hx a.2).comp (y,a) (h₁.prodMk
      (contDiffAt_snd.contMDiffAt.comp (y,a) contMDiffAt_snd))
  exact (back_smooth hs hn hy hz).comp (y,a) (contMDiffAt_fst.prodMk h₂)

end MAKH.OrbitCenter
