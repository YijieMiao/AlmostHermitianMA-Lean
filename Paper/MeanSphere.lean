module
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import MAKH.BTApproxKernel
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Analysis.Distribution.DuBoisReymond
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

/-- Unnormalised spherical means and their radial flux, at the origin. -/
def sphereIntegral (μ : Measure E) (f : E → ℝ) (r : ℝ) :=
  ∫ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂μ.toSphere

def normalIntegral (μ : Measure E) (f : E → ℝ) (r : ℝ) :=
  ∫ θ : sphere (0 : E) 1, fderiv ℝ f (r • (θ : E)) (θ : E) ∂μ.toSphere

omit [Nontrivial E] in
lemma sphere_continuous (hf : Continuous f) : Continuous (sphereIntegral μ f) := by
  have hc : Continuous (Function.uncurry (fun r : ℝ => fun θ : sphere (0 : E) 1 =>
      f (r • (θ : E)))) := by unfold Function.uncurry; fun_prop
  unfold sphereIntegral; simpa using
    continuous_parametric_integral_of_continuous (μ:=μ.toSphere) hc isCompact_univ

omit [Nontrivial E] in
lemma normal_continuous (hf : ContDiff ℝ 2 f) : Continuous (normalIntegral μ f) := by
  have h := hf.continuous_fderiv (by decide)
  have hc : Continuous (Function.uncurry (fun r : ℝ => fun θ : sphere (0 : E) 1 =>
      fderiv ℝ f (r • (θ : E)) (θ : E))) := by unfold Function.uncurry; fun_prop
  unfold normalIntegral; simpa using
    continuous_parametric_integral_of_continuous (μ:=μ.toSphere) hc isCompact_univ

omit [Nontrivial E] in
lemma normal_zero : normalIntegral μ f 0 = 0 := by
  have hi : Integrable (fun θ : sphere (0 : E) 1 => (θ:E)) μ.toSphere := by
    simpa using continuous_subtype_val.continuousOn.integrableOn_compact
      (μ:=μ.toSphere) isCompact_univ
  simp only [normalIntegral,zero_smul]
  rw [(fderiv ℝ f 0).integral_comp_comm hi,TauCeti.integral_toSphere_coe_eq_zero,map_zero]

omit [Nontrivial E] in
theorem sphere_hasDerivAt (hf : ContDiff ℝ 2 f) (t : ℝ) :
    HasDerivAt (sphereIntegral μ f) (normalIntegral μ f t) t := by
  let S := sphere (0 : E) 1
  let U (r : ℝ) (θ : S) := f (r • (θ:E))
  let V (r : ℝ) (θ : S) := fderiv ℝ f (r • (θ:E)) (θ:E)
  have h := hf.continuous_fderiv (by decide)
  have hu (r) : Continuous (U r) := hf.continuous.comp (continuous_const.smul continuous_subtype_val)
  have hv : Continuous (Function.uncurry V) := by unfold Function.uncurry V; fun_prop
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X:=S))).exists_bound_of_continuousOn
    hv.continuousOn
  have ht : Integrable (U t) μ.toSphere := by
    simpa using (hu t).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=U) (F':=V)
    (closedBall_mem_nhds t zero_lt_one) (Eventually.of_forall fun r =>
    (hu r).aestronglyMeasurable) ht
    ((hv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ r hr => hB (r,θ) ⟨hr,mem_univ _⟩)
    (integrable_const B) (Eventually.of_forall fun θ r _ => ?_)).2
  have hh : HasDerivAt (fun s : ℝ => s • (θ:E)) (θ:E) r := by
    simpa using (hasDerivAt_id' r).smul_const (θ:E)
  exact ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r hh)

end MAKH.BT.Radial
