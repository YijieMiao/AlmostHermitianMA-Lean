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
  {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem smooth_partial_derivative {f : E → V → F} {x : E} {v : V}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x,v)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun y => fderiv ℝ (f y))) (x,v) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun z : E × V => f z.1)) ((x,v),v) :=
    h.comp ((x,v),v) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hh.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)

omit [IsManifold I ∞ M] in
set_option maxHeartbeats 1000000 in
/-- Smoothness of the fibre derivative on a product with a general manifold.
The base manifold needs no global chart. -/
theorem smooth_fiber_derivative {f : M → V → F} {x : M} {v : V}
    (h : ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,F) ∞ (Function.uncurry f) (x,v)) :
    ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,V →L[ℝ] F) ∞
      (Function.uncurry (fun y => fderiv ℝ (f y))) (x,v) := by
  have hsymm : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I x).symm (extChartAt I x x) := by
    have ha := contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ∞) x
    rwa [I.range_eq_univ, contMDiffWithinAt_univ] at ha
  have hp : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) ∞
      (fun p : E × V => ((extChartAt I x).symm p.1,p.2)) (extChartAt I x x,v) :=
    (ContMDiffAt.comp (extChartAt I x x,v) hsymm contMDiffAt_fst).prodMk contMDiffAt_snd
  have hc := h.comp_of_eq hp (Prod.ext (extChartAt_to_inv x) rfl)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hc
  have hd := smooth_partial_derivative (f:=fun y => f ((extChartAt I x).symm y)) hc
  rw [← contMDiffAt_iff_contDiffAt, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hd
  have hq : ContMDiffAt (I.prod 𝓘(ℝ,V)) (𝓘(ℝ,E).prod 𝓘(ℝ,V)) ∞
      (fun p : M × V => (extChartAt I x p.1,p.2)) (x,v) :=
    (ContMDiffAt.comp (x,v) contMDiffAt_extChartAt contMDiffAt_fst).prodMk contMDiffAt_snd
  refine (hd.comp (x,v) hq).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I:=I) x)] with p hp'
  simp only [Function.comp_apply, Function.uncurry_apply_pair,(extChartAt I x).left_inv hp']
  rfl

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem smooth_on_fiber {f : M → V → F} {x : M}
    (h : ∀ v, ContMDiffAt (I.prod 𝓘(ℝ,V)) 𝓘(ℝ,F) ∞ (Function.uncurry f) (x,v)) :
    ContDiff ℝ ∞ (f x) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  have hg : ContMDiffAt 𝓘(ℝ,V) (I.prod 𝓘(ℝ,V)) ∞ (fun t => (x,t)) v :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact ((h v).comp v hg).contDiffAt

end MAKH.Profile
