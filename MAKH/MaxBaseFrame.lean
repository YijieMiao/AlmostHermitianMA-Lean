module
public import MAKH.MaxBaseFinal
public import MAKH.GeoPathBase
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Translate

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

/-- Real orthonormal coordinates, dimension equal to the real model dimension. -/
abbrev FrameSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def tangentPotential (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (φ W : M → ℝ) (x : M) (v : TangentSpace I x) :=
  (φ (riemannianExp I M x v) - φ x) / W x

set_option maxHeartbeats 1400000 in
/-- Smooth frame coordinates for the actual Riemannian exponential.
Compactness gives geodesic completeness so no cutoff is necessary. -/
theorem smooth_local_potential {φ W : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y) (x : M) :
    ∃ S : Set M, IsOpen S ∧ x ∈ S ∧ ∃ f : M → FrameSpace E → ℝ,
      ∀ y ∈ S, (∃ e : FrameSpace E ≃ₗᵢ[ℝ] TangentSpace I y,
        f y = tangentPotential I φ W y ∘ e) ∧
        ∀ v, ContMDiffAt (I.prod 𝓘(ℝ,FrameSpace E)) 𝓘(ℝ) ∞ (Function.uncurry f) (y,v) := by
  let e := trivializationAt E (TangentSpace I : M → _) x
  let c := Module.finBasis ℝ E
  let u (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y,hy⟩ i else 0
  let w (z : M × FrameSpace E) : TangentSpace I z.1 := ∑ i, z.2 i • u i z.1
  let F (z : M × FrameSpace E) : TangentBundle I M := ⟨z.1,w z⟩
  refine ⟨e.baseSet,e.open_baseSet,FiberBundle.mem_baseSet_trivializationAt' x,
    fun y v => tangentPotential I φ W y (w (y,v)),?_⟩
  intro y hy
  constructor
  · refine ⟨(e.orthonormalBasis c ⟨y,hy⟩).repr.symm,?_⟩
    funext v
    simp only [Function.comp_apply,← OrthonormalBasis.sum_repr_symm,w,u,dite_eq_left hy]
  intro v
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
  have hr := (hφ _).comp (y,v) (hexp.comp (y,v) hF)
  exact (hr.sub ((hφ y).comp (y,v) hf)).div₀ ((hW y).comp (y,v) hf) (hw y).ne'

end MAKH.Profile
