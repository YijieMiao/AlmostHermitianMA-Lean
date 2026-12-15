module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import MAKH.GeoTripleEstimate

/-! First derivatives of scalar contractions of the curvature tensor in local coordinates. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.AB.Cov
open MAKH.GeoPath MAKH.Riemannian

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
theorem inner_lift {q : E × E × E × E → M} {v : E × E × E × E}
    {X Y : ∀ z, TangentSpace I (q z)}
    (hx : ContMDiffAt 𝓘(ℝ,E × E × E × E) I.tangent ∞
      (fun z => (⟨q z,X z⟩ : TangentBundle I M)) v)
    (hy : ContMDiffAt 𝓘(ℝ,E × E × E × E) I.tangent ∞
      (fun z => (⟨q z,Y z⟩ : TangentBundle I M)) v) :
    ContDiffAt ℝ 1 (fun z => inner ℝ (X z) (Y z)) v := by
  have hs : ContMDiffAt 𝓘(ℝ,E × E × E × E) 𝓘(ℝ) ∞ (fun z => inner ℝ (X z) (Y z)) v :=
    ContMDiffAt.inner_bundle (IB:=I) (F:=E) (E:=fun x : M => TangentSpace I x)
      (b:=q) hx hy
  exact hs.contDiffAt.of_le (by simp)

section
variable {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem chartLift (p : M) {v : E × E × E × E} (hv : v.1 ∈ (extChartAt I₀ p).target)
    {X : E × E × E × E → E} (hx : ContDiffAt ℝ ∞ X v) :
    ContMDiffAt 𝓘(ℝ,E × E × E × E) (I₀).tangent ∞
      (fun z => (⟨(extChartAt I₀ p).symm z.1,chartTangent p z.1 (X z)⟩ : TangentBundle I₀ M)) v := by
  let F : E × E × E × E → TangentBundle I₀ E := fun z => ⟨z.1,X z⟩
  have hF : ContMDiffAt 𝓘(ℝ,E × E × E × E) (I₀).tangent ∞ F v := by
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contDiffAt_fst.contMDiffAt,hx.contMDiffAt.congr_of_eventuallyEq ?_⟩
    filter_upwards with z
    rw [trivializationAt_model_space_apply]
  have he := (contMDiffWithinAt_extChartAt_symm_range (n:=∞) p hv).contMDiffAt
    (by simp [mfld_simps])
  exact (he.contMDiffAt_tangentMap (X:=F v) (m:=∞) (by simp)).comp v hF

def secPair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (x : M) (X Y Z : TangentSpace 𝓘(ℝ,E) x) :=
  inner ℝ ((leviCivitaConnection 𝓘(ℝ,E) M).curvatureTensor x X Y Y) Z

theorem smooth_secPair : SmoothTriple E (secPair E (M:=M)) := by
  intro p v hv
  let q := fun z : E × E × E × E => (extChartAt I₀ p).symm z.1
  have h1 := chartLift p hv (X:=fun z => z.2.1) contDiffAt_snd.fst
  have h2 := chartLift p hv (X:=fun z => z.2.2.1) contDiffAt_snd.snd.fst
  have h3 := chartLift p hv (X:=fun z => z.2.2.2) contDiffAt_snd.snd.snd
  have h := (leviCivitaConnection I₀ M).contMDiffAt_curvatureTensor (f:=q)
    (U:=fun z => chartTangent p z.1 z.2.1) (W:=fun z => chartTangent p z.1 z.2.2.1)
    (σ:=fun z => chartTangent p z.1 z.2.2.1) (n:=∞) (by simp) h1 h2 h2
  exact inner_lift (I:=I₀) (q:=q) (X:=fun z => (leviCivitaConnection I₀ M).curvatureTensor (q z)
      (chartTangent p z.1 z.2.1) (chartTangent p z.1 z.2.2.1) (chartTangent p z.1 z.2.2.1))
    (Y:=fun z => chartTangent p z.1 z.2.2.2) h h3

theorem section_deriv (p : M) {γ : ℝ → M} {t : ℝ} (hp : γ t ∈ (extChartAt I₀ p).source)
    (hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t)
    (W : ∀ s, TangentSpace I₀ (γ s))
    (hW : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (W s)) t) :
    let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ t)
    HasDerivAt (sectionCoord ℝ (F:=E) γ W p)
      (T (alongCurve (leviCivitaConnection I₀ M) γ W t) -
       localConnection E p (γ t) (sectionCoord ℝ (F:=E) γ W p t)
        (T (curveVelocity I₀ γ t))) t := by
  intro T
  let e := trivializationAt E (TangentSpace I₀) p
  have hx : γ t ∈ e.baseSet := by simpa [e] using hp
  have hread := symmL_alongCurveInChartWithin (leviCivitaConnection I₀ M) γ W hx
    (hγ.mdifferentiableWithinAt (s:=univ))
    (differentiableWithinAt_sectionCoord γ W hW.mdifferentiableWithinAt
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ t)))
  rw [alongCurveWithin_univ] at hread
  have he := congrArg (e.continuousLinearMapAt ℝ (γ t)) hread
  rw [e.continuousLinearMapAt_symmL hx,alongCurveInChartWithin_apply] at he
  simp only [derivWithin_univ,(base_coord_deriv p hp hγ).deriv] at he
  have hd : deriv (sectionCoord ℝ (F:=E) γ W p) t =
      T (alongCurve (leviCivitaConnection I₀ M) γ W t) -
       localConnection E p (γ t) (sectionCoord ℝ (F:=E) γ W p t)
        (T (curveVelocity I₀ γ t)) := eq_sub_of_add_eq he
  rw [← hd]
  exact (differentiableAt_sectionCoord γ W hW hx).hasDerivAt

end
end MAKH.AB.Cov
