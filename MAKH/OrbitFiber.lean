module
public import MAKH.OrbitVariance
public import MAKH.PairedVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
namespace MAKH.Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → ℝ} {U : V × V → ℝ}

/-- This is the Riesz lift of the ordinary second differential, including
the order of the two arguments and *no* normalization by the weight. -/
theorem orbitGrad_fderiv (hu : ContDiff ℝ ∞ u) (v X : V) :
    fderiv ℝ (orbitGrad u) v X =
      (InnerProductSpace.toDual ℝ V).symm (Jet.d2 u v X) := by
  let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := ((hu.fderiv_right (m:=1) (by simp)).differentiable (by simp) v).hasFDerivAt
  exact DFunLike.congr_fun (R.hasFDerivAt.comp v hd).fderiv X

theorem orbitGrad_norm_bound (hu : ContDiff ℝ ∞ u) (v : V) :
    ‖fderiv ℝ (orbitGrad u) v‖ ≤ ‖Jet.d2 u v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Jet.d2 u v)) ?_
  intro X
  rw [orbitGrad_fderiv hu,LinearIsometryEquiv.norm_map]
  exact (Jet.d2 u v).le_opNorm X

set_option maxHeartbeats 800000 in
theorem endpoint_represents (hu : ContDiff ℝ ∞ u)
    (he : ∀ v, U (0,v) = u v) (hU : ∀ v, ContDiffAt ℝ 2 U (0,v)) (h : ℝ → V) :
    Paired.Represents (fun z => fderiv ℝ (orbitGrad u) (h z)) U h := by
  intro z _ X Y
  rw [orbitGrad_fderiv hu,InnerProductSpace.toDual_symm_apply]
  let i := inr ℝ V V
  have hD (v : V) : ContDiffAt ℝ 2 U (i v) := hU v
  have hEq : U ∘ i = u := funext he
  have hf : fderiv ℝ u = fun z => (fderiv ℝ U (i z)).comp i := by
    rw [← hEq]
    funext t
    exact (((hD t).differentiableAt (by simp)).hasFDerivAt.comp t i.hasFDerivAt).fderiv
  let L := (compL ℝ V (V × V) ℝ).flip i
  have hd := L.hasFDerivAt.comp (h z)
    ((((hD (h z)).fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp
      (h z) i.hasFDerivAt)
  rw [Jet.d2,hf]
  change fderiv ℝ (L ∘ (fderiv ℝ U ∘ i)) (h z) X Y = _
  rw [hd.fderiv]
  rfl

end MAKH.Profile
